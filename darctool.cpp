#define _CRT_SECURE_NO_WARNINGS
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sys/stat.h>
#include <cerrno>
#include <cctype>
#include <string>
#include <vector>
#include <algorithm>

#ifdef _WIN32
#include <windows.h>
#include <direct.h>
#include <io.h>
#define PATH_SEPERATOR '\\'
#define PATH_SEPERATOR_STR "\\"
#else
#include <sys/stat.h>
#include <sys/types.h>
#include <dirent.h>
#define PATH_SEPERATOR '/'
#define PATH_SEPERATOR_STR "/"
#endif

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef signed char s8;
typedef signed short s16;
typedef signed int s32;
typedef signed long long s64;

struct darc_header {
    u8 magicnum[4];
    u8 bom[2];
    u8 headerlen[2];
    u8 version[4];
    u8 filesize[4];
    u8 table_offset[4];
    u8 table_size[4];
    u8 filedata_offset[4];
};

struct darc_table_entry {
    u8 filename_offset[4];
    u8 offset[4];
    u8 size[4];
};

struct darcbuild_table_entry {
    u32 initialized;
    u32 entryindex;
    u32 total_children;
    darcbuild_table_entry* next;
    darcbuild_table_entry* child;
    darcbuild_table_entry* parent;
    darc_table_entry entry;
    char fs_path[1024];
    u16 arc_name[256];
};

static u32 table_size = 0;
static u32 filenametable_offset = 0;
static u32 total_table_entries = 0;
static u32 fn_offset_raw = 0, fn_offset = 0;
static u32 filedata_offset = 0, filedata_size = 0;
static u32 filenametable_curentryoffset = 0;
static u8* tablebuf = NULL;
static darc_table_entry* table = NULL;
static darcbuild_table_entry* buildtable_firstentry = NULL;
static FILE* farchive = NULL;
static char* fs_directory_path = NULL;
static char basearc_path[1024];
static struct stat filestats;

static u32 align(u32 offset, u32 alignment) {
    u32 mask = ~(alignment - 1);
    return (offset + (alignment - 1)) & mask;
}

static u64 getle64(const u8* p) {
    u64 n = p[0];
    n |= (u64)p[1] << 8;
    n |= (u64)p[2] << 16;
    n |= (u64)p[3] << 24;
    n |= (u64)p[4] << 32;
    n |= (u64)p[5] << 40;
    n |= (u64)p[6] << 48;
    n |= (u64)p[7] << 56;
    return n;
}

static u32 getle32(const u8* p) {
    return (p[0] << 0) | (p[1] << 8) | (p[2] << 16) | (p[3] << 24);
}

static u32 getle16(const u8* p) {
    return (p[0] << 0) | (p[1] << 8);
}

static void putle16(u8* p, u16 n) {
    p[0] = (u8)(n & 0xFF);
    p[1] = (u8)((n >> 8) & 0xFF);
}

static void putle32(u8* p, u32 n) {
    p[0] = (u8)(n & 0xFF);
    p[1] = (u8)((n >> 8) & 0xFF);
    p[2] = (u8)((n >> 16) & 0xFF);
    p[3] = (u8)((n >> 24) & 0xFF);
}

static int makedir(const char* dir) {
#ifdef _WIN32
    return _mkdir(dir);
#else
    return mkdir(dir, 0777);
#endif
}

static void convert_utf8_to_utf16le(const char* utf8, u16* utf16le, int max_chars) {
    int i;
    int len = (int)strlen(utf8);
    for (i = 0; i < len && i < max_chars - 1; i++) {
        utf16le[i] = (u16)(unsigned char)utf8[i];
        if (utf8[i] & 0x80) {
            if ((utf8[i] & 0xE0) == 0xC0 && i + 1 < len) {
                utf16le[i] = ((utf8[i] & 0x1F) << 6) | (utf8[i + 1] & 0x3F);
                i++;
            }
            else if ((utf8[i] & 0xF0) == 0xE0 && i + 2 < len) {
                utf16le[i] = ((utf8[i] & 0x0F) << 12) | ((utf8[i + 1] & 0x3F) << 6) | (utf8[i + 2] & 0x3F);
                i += 2;
            }
        }
    }
    utf16le[i] = 0;
}

static void convert_utf16le_to_utf8(const u16* utf16le, char* utf8, int max_chars) {
    int i, j = 0;
    for (i = 0; utf16le[i] != 0 && j < max_chars - 1; i++) {
        u16 c = utf16le[i];
        if (c < 0x80) {
            utf8[j++] = (char)c;
        }
        else if (c < 0x800) {
            utf8[j++] = 0xC0 | (c >> 6);
            utf8[j++] = 0x80 | (c & 0x3F);
        }
        else {
            utf8[j++] = 0xE0 | (c >> 12);
            utf8[j++] = 0x80 | ((c >> 6) & 0x3F);
            utf8[j++] = 0x80 | (c & 0x3F);
        }
    }
    utf8[j] = 0;
}

static int extract_darc(u32 start_entry, u32 end_entry) {
    u32 pos, pos2;
    u32 typeflag;
    u32 offset, size;
    int ret = 0;
    size_t tmpsize;
    FILE* f = NULL;
    u8* filebuf = NULL;
    char filenameout[256];
    char arcpath[1024];
    char tmp_path[1024];
    char fs_path[1024];

    for (pos = start_entry; pos < end_entry; pos++) {
        fn_offset_raw = getle32(table[pos].filename_offset);
        fn_offset = fn_offset_raw & 0xffffff;
        typeflag = fn_offset_raw & 0x01000000;
        if (typeflag) typeflag = 1;
        offset = getle32(table[pos].offset);
        size = getle32(table[pos].size);

        if (fn_offset >= table_size - filenametable_offset) {
            printf("文件名偏移无效\n");
            return 8;
        }

        memset(filenameout, 0, sizeof(filenameout));
        convert_utf16le_to_utf8((const u16*)&tablebuf[filenametable_offset + fn_offset], filenameout, sizeof(filenameout));

        memset(arcpath, 0, sizeof(arcpath));
        snprintf(arcpath, sizeof(arcpath) - 1, "%s%s", basearc_path, filenameout);
        memset(fs_path, 0, sizeof(fs_path));
        snprintf(fs_path, sizeof(fs_path) - 1, "%s%s", fs_directory_path, arcpath);
        printf("%s\n", arcpath);

        if (typeflag) {
            if (size > total_table_entries) {
                printf("目录大小值无效\n");
                return 10;
            }
            makedir(fs_path);
            pos2 = (u32)strlen(basearc_path);
            memset(tmp_path, 0, sizeof(tmp_path));
            snprintf(tmp_path, sizeof(tmp_path) - 1, "%s%s%c", basearc_path, filenameout, PATH_SEPERATOR);
            memset(basearc_path, 0, sizeof(basearc_path));
            strncpy(basearc_path, tmp_path, sizeof(basearc_path) - 1);
            ret = extract_darc(pos + 1, size);
            if (ret) return ret;
            pos = size - 1;
            memset(&basearc_path[pos2], 0, sizeof(basearc_path) - pos2);
        }
        else {
            long long file_size = (long long)filestats.st_size;
            long long file_offset = (long long)offset;
            long long file_end = file_offset + (long long)size;

            if ((file_offset >= file_size) || ((long long)size >= file_size) || (file_end > file_size)) {
                printf("此文件的偏移量/大小字段对此档案无效\n");
                return 4;
            }

            fseek(farchive, (long)offset, SEEK_SET);
            filebuf = (u8*)malloc(size);
            if (filebuf == NULL) {
                printf("无法分配文件缓冲区内存\n");
                return 13;
            }
            memset(filebuf, 0, size);
            tmpsize = fread(filebuf, 1, size, farchive);
            if (tmpsize != size) {
                printf("从档案读取文件数据失败\n");
                free(filebuf);
                return 12;
            }
            f = fopen(fs_path, "wb");
            if (f == NULL) {
                printf("无法打开以下文件路径进行写入: %s\n", fs_path);
                free(filebuf);
                return 10;
            }
            tmpsize = fwrite(filebuf, 1, size, f);
            fclose(f);
            free(filebuf);
            filebuf = NULL;
            if (tmpsize != size) {
                printf("写入输出文件失败\n");
                return 11;
            }
        }
    }
    return 0;
}

#ifdef _WIN32
static int build_darc_table(darcbuild_table_entry* startentry) {
    struct _finddata_t fileinfo;
    intptr_t handle;
    char search_path[1024];
    u32 pos2;
    u32 direntry_index = 0;
    darcbuild_table_entry* curentry = startentry, * newentry = NULL;
    char tmp_path[1024];
    char arcpath[1024];
    char filename_utf8[256];

    snprintf(search_path, sizeof(search_path), "%s*", basearc_path);
    handle = _findfirst(search_path, &fileinfo);
    if (handle == -1) {
        printf("无法打开文件系统目录: %s\n", basearc_path);
        return 12;
    }

    do {
        if (strcmp(fileinfo.name, ".") == 0 || strcmp(fileinfo.name, "..") == 0) continue;

        strcpy(filename_utf8, fileinfo.name);

        if (direntry_index) {
            newentry = (darcbuild_table_entry*)malloc(sizeof(darcbuild_table_entry));
            if (newentry == NULL) {
                printf("无法为表格条目分配内存\n");
                _findclose(handle);
                return 5;
            }
            memset(newentry, 0, sizeof(darcbuild_table_entry));
            curentry->next = newentry;
            curentry = newentry;
            newentry = NULL;
        }

        memset(arcpath, 0, sizeof(arcpath));
        snprintf(arcpath, sizeof(arcpath) - 1, "%s%s", basearc_path, filename_utf8);
        curentry->initialized = 1;
        strncpy(curentry->fs_path, arcpath, sizeof(curentry->fs_path) - 1);
        printf("%s\n", arcpath);

        convert_utf8_to_utf16le(filename_utf8, curentry->arc_name, 256);

        struct _stat64 objstats64;
        if (_stat64(arcpath, &objstats64) == -1) {
            printf("无法获取对象状态: %s (错误码: %d)\n", arcpath, errno);
            _findclose(handle);
            return 14;
        }

        if ((objstats64.st_mode & _S_IFMT) == _S_IFDIR) {
            printf("目录\n");
            putle32(curentry->entry.filename_offset, 0x01000000);
            pos2 = (u32)strlen(basearc_path);
            memset(tmp_path, 0, sizeof(tmp_path));
            snprintf(tmp_path, sizeof(tmp_path) - 1, "%s%s%c", basearc_path, filename_utf8, PATH_SEPERATOR);
            memset(basearc_path, 0, sizeof(basearc_path));
            strncpy(basearc_path, tmp_path, sizeof(basearc_path) - 1);
            newentry = (darcbuild_table_entry*)malloc(sizeof(darcbuild_table_entry));
            if (newentry == NULL) {
                printf("无法为表格条目分配内存\n");
                _findclose(handle);
                return 5;
            }
            memset(newentry, 0, sizeof(darcbuild_table_entry));
            curentry->child = newentry;
            newentry->parent = curentry;
            build_darc_table(newentry);
            if (!newentry->initialized) {
                free(newentry);
                curentry->child = NULL;
            }
            newentry = NULL;
            memset(&basearc_path[pos2], 0, sizeof(basearc_path) - pos2);
        }
        else if ((objstats64.st_mode & _S_IFMT) == _S_IFREG) {
            printf("文件\n");
            putle32(curentry->entry.size, (u32)objstats64.st_size);
        }
        else {
            printf("无效的文件系统对象类型\n");
            _findclose(handle);
            return 14;
        }
        direntry_index++;
    } while (_findnext(handle, &fileinfo) == 0);

    _findclose(handle);
    return 0;
}
#endif

static int update_darc_table(darcbuild_table_entry* startentry) {
    darcbuild_table_entry* curentry = startentry, * newentry;
    u32 pos;
    while (curentry) {
        curentry->entryindex = total_table_entries;
        putle32(curentry->entry.filename_offset, getle32(curentry->entry.filename_offset) + filenametable_curentryoffset);
        for (pos = 0; pos < 255; pos++) {
            if (curentry->arc_name[pos] == 0) break;
        }
        filenametable_curentryoffset += ((pos + 1) * 2);
        total_table_entries++;
        if (curentry->child) update_darc_table(curentry->child);
        newentry = startentry->parent;
        while (newentry) {
            newentry->total_children++;
            newentry = newentry->parent;
        }
        newentry = curentry->next;
        curentry = newentry;
    }
    return 0;
}

static int update_darc_table_final(darcbuild_table_entry* startentry) {
    darcbuild_table_entry* curentry = startentry, * newentry;
    u32 type;
    while (curentry) {
        if ((getle32(curentry->entry.filename_offset) & 0x01000000) == 0) {
            type = 0;
            const char* path = curentry->fs_path;
            size_t len = strlen(path);
            if (len >= 6 && strcmp(&path[len - 6], ".bclim") == 0) type = 1;
            if (type) {
                filedata_offset = (filedata_offset + 0x7f) & ~0x7f;
            }
            putle32(curentry->entry.offset, filedata_offset);
            filedata_offset += getle32(curentry->entry.size);
            if (curentry->entryindex != total_table_entries - 1) filedata_offset = (filedata_offset + 0x1f) & ~0x1f;
        }
        else {
            putle32(curentry->entry.offset, 0x1);
            putle32(curentry->entry.size, curentry->entryindex + 1 + curentry->total_children);
        }
        if (curentry->child) update_darc_table_final(curentry->child);
        newentry = curentry->next;
        curentry = newentry;
    }
    return 0;
}

static int build_darc(darcbuild_table_entry* startentry) {
    int ret = 0;
    u32 tmp;
    ret = build_darc_table(startentry);
    if (ret) return ret;
    if (!startentry->initialized) {
        printf("错误: 第一个表格实际条目未初始化，输入根目录可能为空\n");
        return 16;
    }
    filenametable_curentryoffset = 0x6;
    total_table_entries = 2;
    ret = update_darc_table(startentry);
    if (ret) return ret;
    filenametable_offset = total_table_entries * sizeof(darc_table_entry);
    table_size = filenametable_offset + filenametable_curentryoffset;
    table_size = (table_size + 0x3) & ~0x3;
    filedata_offset = 0x1c + table_size;
    tmp = filedata_offset & 0x1f;
    if (tmp) {
        table_size += 0x20 - tmp;
        filedata_offset += 0x20 - tmp;
    }
    printf("总表格条目数: 0x%x\n", total_table_entries);
    ret = update_darc_table_final(startentry);
    if (ret) return ret;
    return 0;
}

static int writeout_table_entries(darcbuild_table_entry* startentry, int type) {
    darcbuild_table_entry* curentry = startentry, * newentry;
    size_t transfersize;
    u32 pos;
    u32 size;
    u32 tmp0 = 0, tmp1 = 0;
    FILE* f = NULL;
    u8* filebuf = NULL;

    while (curentry) {
        if (type == 0) {
            transfersize = fwrite(&curentry->entry, 1, sizeof(darc_table_entry), farchive);
            if (transfersize != sizeof(darc_table_entry)) {
                printf("写入表格条目到文件失败\n");
                return 15;
            }
        }
        else if (type == 1) {
            for (pos = 0; pos < 255; pos++) {
                if (curentry->arc_name[pos] == 0) break;
            }
            pos = (pos + 1) * 2;
            transfersize = fwrite(curentry->arc_name, 1, pos, farchive);
            if (transfersize != pos) {
                printf("写入对象名称条目到文件失败\n");
                return 15;
            }
        }
        else if (type == 2) {
            if ((getle32(curentry->entry.filename_offset) & 0x01000000) == 0) {
                size = getle32(curentry->entry.size);
                tmp0 = getle32(curentry->entry.offset);
                tmp1 = 0;

                long current_pos = ftell(farchive);
                long target_pos = (long)tmp0;

                while (current_pos < target_pos) {
                    transfersize = fwrite(&tmp1, 1, 1, farchive);
                    if (transfersize != 1) {
                        printf("写入文件数据填充失败\n");
                        return 15;
                    }
                    current_pos = ftell(farchive);
                }

                filebuf = (u8*)malloc(size);
                if (filebuf == NULL) {
                    printf("无法为文件缓冲区分配内存\n");
                    return 13;
                }
                memset(filebuf, 0, size);
                f = fopen(curentry->fs_path, "rb");
                if (f == NULL) {
                    printf("无法打开以下文件进行读取: %s\n", curentry->fs_path);
                    free(filebuf);
                    return 10;
                }
                transfersize = fread(filebuf, 1, size, f);
                fclose(f);
                if (transfersize != size) {
                    printf("从文件系统文件读取文件数据失败\n");
                    free(filebuf);
                    return 15;
                }
                transfersize = fwrite(filebuf, 1, size, farchive);
                free(filebuf);
                if (transfersize != size) {
                    printf("写入文件数据到档案文件失败\n");
                    return 15;
                }
            }
        }

        if (curentry->child) {
            int child_ret = writeout_table_entries(curentry->child, type);
            if (child_ret != 0) {
                return child_ret;
            }
        }

        newentry = curentry->next;
        curentry = newentry;
    }

    return 0;
}

static void free_buildtable(darcbuild_table_entry* startentry) {
    darcbuild_table_entry* curentry = startentry, * newentry;
    while (curentry) {
        if (curentry->child) free_buildtable(curentry->child);
        newentry = curentry->next;
        free(curentry);
        curentry = newentry;
    }
}

int main(int argc, char** argv) {
    if (argc < 3) {
        printf("darctool\n");
        printf("使用方法:\n");
        printf("提取: %s -e <.darc文件>\n", argv[0]);
        printf("打包: %s -c <目录>\n", argv[0]);
        return 0;
    }

    char mode = 0;
    const char* input_path = NULL;

    if (strcmp(argv[1], "-e") == 0 || strcmp(argv[1], "--extract") == 0) {
        mode = 'e';
        input_path = argv[2];
    }
    else if (strcmp(argv[1], "-c") == 0 || strcmp(argv[1], "--create") == 0) {
        mode = 'c';
        input_path = argv[2];
    }
    else {
        printf("无效的模式，使用-e提取或-c打包\n");
        return 1;
    }

    if (mode == 'e') {
        std::string input_str = input_path;
        size_t last_slash = input_str.find_last_of(PATH_SEPERATOR);
        size_t last_dot = input_str.find_last_of('.');

        std::string dir_path = (last_slash != std::string::npos) ?
            input_str.substr(0, last_slash + 1) : "./";
        std::string base_name = (last_slash != std::string::npos) ?
            input_str.substr(last_slash + 1) : input_str;

        if (last_dot != std::string::npos && last_dot > last_slash) {
            base_name = base_name.substr(0, last_dot - last_slash - 1);
        }

        std::string output_dir = dir_path + base_name;

        printf("正在解包 %s 到 %s\n", input_path, output_dir.c_str());

        std::string mkdir_cmd = dir_path;
        for (size_t i = 0; i < mkdir_cmd.length(); i++) {
            if (mkdir_cmd[i] == PATH_SEPERATOR) {
                std::string subdir = mkdir_cmd.substr(0, i + 1);
                if (subdir.length() > 1) {
                    makedir(subdir.c_str());
                }
            }
        }
        makedir(output_dir.c_str());

        if (stat(input_path, &filestats) == -1) {
            printf("无法获取输入档案文件状态: %s (错误码: %d)\n", input_path, errno);
            return 2;
        }

        farchive = fopen(input_path, "rb");
        if (farchive == NULL) {
            printf("无法打开输入档案文件: %s (错误码: %d)\n", input_path, errno);
            return 2;
        }

        darc_header header;
        memset(&header, 0, sizeof(darc_header));

        if (fread(&header, 1, sizeof(darc_header), farchive) != sizeof(darc_header)) {
            printf("读取文件头失败\n");
            fclose(farchive);
            return 3;
        }

        if (getle32(header.magicnum) != 0x63726164) {
            printf("无效的档案魔数\n");
            fclose(farchive);
            return 4;
        }

        if (getle16(header.bom) != 0xfeff) {
            printf("无效的档案BOM\n");
            fclose(farchive);
            return 4;
        }

        if (getle16(header.headerlen) != 0x1c) {
            printf("无效的档案头部长度\n");
            fclose(farchive);
            return 4;
        }

        if (getle32(header.version) != 0x1000000) {
            printf("无效的档案版本\n");
            fclose(farchive);
            return 4;
        }

        u32 tmp0 = getle32(header.table_offset);
        u32 tmp1 = getle32(header.table_size);
        filedata_offset = getle32(header.filedata_offset);

        u64 file_size = (u64)filestats.st_size;
        if ((u64)tmp0 >= file_size || (u64)tmp1 >= file_size || (u64)tmp0 + (u64)tmp1 >= file_size || (u64)filedata_offset >= file_size) {
            printf("文件头中的偏移量/大小字段对此文件大小无效\n");
            fclose(farchive);
            return 4;
        }

        table_size = getle32(header.table_size);
        tablebuf = (u8*)malloc(table_size);
        if (tablebuf == NULL) {
            printf("无法分配表格内存\n");
            fclose(farchive);
            return 5;
        }
        memset(tablebuf, 0, table_size);
        table = (darc_table_entry*)tablebuf;

        if (fread(tablebuf, 1, table_size, farchive) != table_size) {
            printf("读取表格失败\n");
            fclose(farchive);
            free(tablebuf);
            return 3;
        }

        tmp0 = getle32(table[0].size) & 0xffffff;
        filenametable_offset = tmp0 * sizeof(darc_table_entry);
        if (getle32(header.table_size) < filenametable_offset) {
            printf("表格中第一个条目的大小字段太大\n");
            fclose(farchive);
            free(tablebuf);
            return 6;
        }

        total_table_entries = tmp0;
        printf("总表格条目数: 0x%x\n", total_table_entries);

        if (total_table_entries < 2) {
            printf("表格条目总数无效\n");
            fclose(farchive);
            free(tablebuf);
            return 7;
        }

        fs_directory_path = (char*)output_dir.c_str();
        memset(basearc_path, 0, sizeof(basearc_path));
        basearc_path[0] = PATH_SEPERATOR;

        int ret = extract_darc(2, total_table_entries);

        fclose(farchive);
        free(tablebuf);

        if (ret == 0) {
            printf("成功解包到: %s\n", output_dir.c_str());
        }
        else {
            printf("解包失败，错误码: %d\n", ret);
        }

        return ret;
    }
    else if (mode == 'c') {
        std::string input_str = input_path;
        size_t last_slash = input_str.find_last_of(PATH_SEPERATOR);

        std::string dir_path = (last_slash != std::string::npos) ?
            input_str.substr(0, last_slash + 1) : "./";
        std::string base_name = (last_slash != std::string::npos) ?
            input_str.substr(last_slash + 1) : input_str;

        std::string output_file = dir_path + base_name + ".darc";

        printf("正在从目录 %s 创建档案 %s\n", input_path, output_file.c_str());

        fs_directory_path = (char*)input_path;

        buildtable_firstentry = (darcbuild_table_entry*)malloc(sizeof(darcbuild_table_entry));
        if (buildtable_firstentry == NULL) {
            printf("无法为首个表格条目分配内存\n");
            return 5;
        }
        memset(buildtable_firstentry, 0, sizeof(darcbuild_table_entry));

        memset(basearc_path, 0, sizeof(basearc_path));
        strcpy(basearc_path, input_path);
        size_t len = strlen(basearc_path);
        if (len > 0 && basearc_path[len - 1] != PATH_SEPERATOR) {
            basearc_path[len] = PATH_SEPERATOR;
            basearc_path[len + 1] = '\0';
        }

        printf("正在构建档案文件系统...\n");
        int ret = build_darc(buildtable_firstentry);

        if (ret == 0) {
            farchive = fopen(output_file.c_str(), "wb");
            if (farchive == NULL) {
                printf("无法打开输出文件: %s (错误码: %d)\n", output_file.c_str(), errno);
                free_buildtable(buildtable_firstentry);
                return 2;
            }

            darc_header header;
            memset(&header, 0, sizeof(darc_header));
            putle32(header.magicnum, 0x63726164);
            putle16(header.bom, 0xfeff);
            putle16(header.headerlen, 0x1c);
            putle32(header.version, 0x1000000);
            putle32(header.table_offset, 0x1c);

            u32 tmp0 = 0x1c + table_size;
            putle32(header.table_size, table_size);
            putle32(header.filedata_offset, tmp0);
            putle32(header.filesize, filedata_offset);

            printf("正在将实际数据写入档案...\n");
            size_t transfersize = fwrite(&header, 1, sizeof(darc_header), farchive);
            if (transfersize != sizeof(darc_header)) {
                printf("写入darc文件头失败\n");
                ret = 15;
            }

            if (ret == 0) {
                darc_table_entry tmpentries[2];
                memset(tmpentries, 0, sizeof(tmpentries));
                putle32(tmpentries[0].filename_offset, 0x01000000 + 0x0);
                putle32(tmpentries[1].filename_offset, 0x01000000 + 0x2);
                putle32(tmpentries[0].size, total_table_entries);
                putle32(tmpentries[1].size, total_table_entries);

                transfersize = fwrite(tmpentries, 1, sizeof(tmpentries), farchive);
                if (transfersize != sizeof(tmpentries)) {
                    printf("写入初始表格条目失败\n");
                    ret = 15;
                }
            }

            if (ret == 0) ret = writeout_table_entries(buildtable_firstentry, 0);

            if (ret == 0) {
                u16 tmpstr[3] = { 0x0, 0x2e, 0x0 };
                transfersize = fwrite(tmpstr, 1, sizeof(tmpstr), farchive);
                if (transfersize != sizeof(tmpstr)) {
                    printf("写入初始对象名称失败\n");
                    ret = 15;
                }
            }

            if (ret == 0) ret = writeout_table_entries(buildtable_firstentry, 1);

            if (ret == 0) {
                u32 tmp1 = 0;
                long current_pos = ftell(farchive);
                long target_pos = (long)tmp0;
                while (current_pos < target_pos) {
                    transfersize = fwrite(&tmp1, 1, 1, farchive);
                    if (transfersize != 1) {
                        printf("写入文件数据填充失败\n");
                        ret = 15;
                        break;
                    }
                    current_pos = ftell(farchive);
                }
            }

            if (ret == 0) ret = writeout_table_entries(buildtable_firstentry, 2);

            fclose(farchive);
        }

        free_buildtable(buildtable_firstentry);
        buildtable_firstentry = NULL;

        if (ret == 0) {
            printf("档案创建成功: %s\n", output_file.c_str());
        }
        else {
            printf("档案创建失败，错误码: %d\n", ret);
        }

        return ret;
    }

    return 0;
}