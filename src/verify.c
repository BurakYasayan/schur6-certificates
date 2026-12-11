#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int *data;
    size_t len;
    size_t cap;
} IntVec;

static void vec_init(IntVec *v) {
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void vec_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static int vec_push(IntVec *v, int val) {
    if (v->len == v->cap) {
        size_t new_cap = (v->cap == 0) ? 64 : (v->cap * 2);
        if (new_cap < v->cap || new_cap > SIZE_MAX / sizeof(int)) {
            return -1;
        }
        int *p = (int *)realloc(v->data, new_cap * sizeof(int));
        if (!p) {
            return -1;
        }
        v->data = p;
        v->cap = new_cap;
    }
    v->data[v->len++] = val;
    return 0;
}

static int parse_long_strict(const char *s, long *out) {
    if (!s || *s == '\0') {
        return -1;
    }
    if (!isdigit((unsigned char)s[0]) && s[0] != '+' && s[0] != '-') {
        return -1;
    }
    if ((s[0] == '+' || s[0] == '-') && !isdigit((unsigned char)s[1])) {
        return -1;
    }
    for (const char *p = (s[0] == '+' || s[0] == '-') ? s + 1 : s; *p; ++p) {
        if (!isdigit((unsigned char)*p)) {
            return -1;
        }
    }
    errno = 0;
    char *end = NULL;
    long v = strtol(s, &end, 10);
    if (errno == ERANGE || end == s || *end != '\0') {
        return -1;
    }
    *out = v;
    return 0;
}

static int ends_with_json_ci(const char *path) {
    size_t len = strlen(path);
    if (len < 5) {
        return 0;
    }
    const char *ext = path + (len - 5);
    return tolower((unsigned char)ext[0]) == '.' &&
           tolower((unsigned char)ext[1]) == 'j' &&
           tolower((unsigned char)ext[2]) == 's' &&
           tolower((unsigned char)ext[3]) == 'o' &&
           tolower((unsigned char)ext[4]) == 'n';
}

static char *read_entire_file(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "INVALID_INPUT: cannot open '%s': %s\n", path, strerror(errno));
        return NULL;
    }

    size_t cap = 4096;
    size_t len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) {
        fclose(fp);
        fprintf(stderr, "INVALID_INPUT: out of memory reading '%s'\n", path);
        return NULL;
    }

    for (;;) {
        if (len + 1 >= cap) {
            size_t new_cap = cap * 2;
            if (new_cap < cap) {
                free(buf);
                fclose(fp);
                fprintf(stderr, "INVALID_INPUT: file too large '%s'\n", path);
                return NULL;
            }
            char *nb = (char *)realloc(buf, new_cap);
            if (!nb) {
                free(buf);
                fclose(fp);
                fprintf(stderr, "INVALID_INPUT: out of memory reading '%s'\n", path);
                return NULL;
            }
            buf = nb;
            cap = new_cap;
        }
        size_t nread = fread(buf + len, 1, cap - len - 1, fp);
        len += nread;
        if (nread == 0) {
            if (ferror(fp)) {
                free(buf);
                fclose(fp);
                fprintf(stderr, "INVALID_INPUT: read error on '%s'\n", path);
                return NULL;
            }
            break;
        }
    }
    fclose(fp);
    buf[len] = '\0';

    if (memchr(buf, '\0', len) != NULL) {
        free(buf);
        fprintf(stderr, "INVALID_INPUT: file contains NUL byte\n");
        return NULL;
    }

    *out_len = len;
    return buf;
}

typedef struct {
    const char *p;
} JsonCursor;

static void json_skip_ws(JsonCursor *c) {
    while (*c->p == ' ' || *c->p == '\t' || *c->p == '\n' || *c->p == '\r') {
        c->p++;
    }
}

static int json_parse_string(JsonCursor *c, char **out_str) {
    json_skip_ws(c);
    if (*c->p != '"') {
        return -1;
    }
    c->p++;
    const char *start = c->p;
    size_t cap = 32;
    size_t len = 0;
    char *buf = out_str ? (char *)malloc(cap) : NULL;
    if (out_str && !buf) {
        return -1;
    }

    while (*c->p != '\0' && *c->p != '"') {
        unsigned char ch = (unsigned char)*c->p;
        if (ch < 0x20) {
            free(buf);
            return -1;
        }
        char out_ch = (char)ch;
        if (ch == '\\') {
            c->p++;
            char esc = *c->p;
            if (esc == '\0') {
                free(buf);
                return -1;
            }
            switch (esc) {
                case '"': out_ch = '"'; break;
                case '\\': out_ch = '\\'; break;
                case '/': out_ch = '/'; break;
                case 'b': out_ch = '\b'; break;
                case 'f': out_ch = '\f'; break;
                case 'n': out_ch = '\n'; break;
                case 'r': out_ch = '\r'; break;
                case 't': out_ch = '\t'; break;
                case 'u': {
                    for (int i = 1; i <= 4; ++i) {
                        if (!isxdigit((unsigned char)c->p[i])) {
                            free(buf);
                            return -1;
                        }
                    }
                    c->p += 4;
                    out_ch = '?';
                    break;
                }
                default:
                    free(buf);
                    return -1;
            }
        }
        if (out_str) {
            if (len + 2 >= cap) {
                size_t new_cap = cap * 2;
                char *nb = (char *)realloc(buf, new_cap);
                if (!nb) {
                    free(buf);
                    return -1;
                }
                buf = nb;
                cap = new_cap;
            }
            buf[len++] = out_ch;
        }
        c->p++;
    }
    (void)start;
    if (*c->p != '"') {
        free(buf);
        return -1;
    }
    c->p++;
    if (out_str) {
        buf[len] = '\0';
        *out_str = buf;
    }
    return 0;
}

static int json_parse_strict_int(JsonCursor *c, long *out) {
    json_skip_ws(c);
    const char *s = c->p;
    if (*s == '-') {
        s++;
    }
    if (!isdigit((unsigned char)*s)) {
        return -1;
    }
    if (*s == '0' && isdigit((unsigned char)s[1])) {
        return -1;
    }
    while (isdigit((unsigned char)*s)) {
        s++;
    }
    if (*s == '.' || *s == 'e' || *s == 'E') {
        return -1;
    }

    size_t n = (size_t)(s - c->p);
    if (n == 0 || n >= 64) {
        return -1;
    }
    char tmp[64];
    memcpy(tmp, c->p, n);
    tmp[n] = '\0';

    long v = 0;
    if (parse_long_strict(tmp, &v) != 0) {
        return -1;
    }
    c->p = s;
    *out = v;
    return 0;
}

static int json_skip_value(JsonCursor *c, int depth);

static int json_skip_number(JsonCursor *c) {
    json_skip_ws(c);
    const char *s = c->p;
    if (*s == '-') {
        s++;
    }
    if (!isdigit((unsigned char)*s)) {
        return -1;
    }
    if (*s == '0' && isdigit((unsigned char)s[1])) {
        return -1;
    }
    while (isdigit((unsigned char)*s)) {
        s++;
    }
    if (*s == '.') {
        s++;
        if (!isdigit((unsigned char)*s)) {
            return -1;
        }
        while (isdigit((unsigned char)*s)) {
            s++;
        }
    }
    if (*s == 'e' || *s == 'E') {
        s++;
        if (*s == '+' || *s == '-') {
            s++;
        }
        if (!isdigit((unsigned char)*s)) {
            return -1;
        }
        while (isdigit((unsigned char)*s)) {
            s++;
        }
    }
    c->p = s;
    return 0;
}

static int json_skip_value(JsonCursor *c, int depth) {
    if (depth > 256) {
        return -1;
    }
    json_skip_ws(c);
    char ch = *c->p;
    if (ch == '"') {
        return json_parse_string(c, NULL);
    }
    if (ch == '{') {
        c->p++;
        json_skip_ws(c);
        if (*c->p == '}') {
            c->p++;
            return 0;
        }
        for (;;) {
            if (json_parse_string(c, NULL) != 0) {
                return -1;
            }
            json_skip_ws(c);
            if (*c->p != ':') {
                return -1;
            }
            c->p++;
            if (json_skip_value(c, depth + 1) != 0) {
                return -1;
            }
            json_skip_ws(c);
            if (*c->p == ',') {
                c->p++;
                continue;
            }
            if (*c->p == '}') {
                c->p++;
                return 0;
            }
            return -1;
        }
    }
    if (ch == '[') {
        c->p++;
        json_skip_ws(c);
        if (*c->p == ']') {
            c->p++;
            return 0;
        }
        for (;;) {
            if (json_skip_value(c, depth + 1) != 0) {
                return -1;
            }
            json_skip_ws(c);
            if (*c->p == ',') {
                c->p++;
                continue;
            }
            if (*c->p == ']') {
                c->p++;
                return 0;
            }
            return -1;
        }
    }
    if (strncmp(c->p, "true", 4) == 0) {
        c->p += 4;
        return 0;
    }
    if (strncmp(c->p, "false", 5) == 0) {
        c->p += 5;
        return 0;
    }
    if (strncmp(c->p, "null", 4) == 0) {
        c->p += 4;
        return 0;
    }
    return json_skip_number(c);
}

static int json_parse_int_array(JsonCursor *c, IntVec *out) {
    json_skip_ws(c);
    if (*c->p != '[') {
        return -1;
    }
    c->p++;
    json_skip_ws(c);
    if (*c->p == ']') {
        c->p++;
        return 0;
    }
    for (;;) {
        long v = 0;
        if (json_parse_strict_int(c, &v) != 0) {
            return -1;
        }
        if (v < INT_MIN || v > INT_MAX || vec_push(out, (int)v) != 0) {
            return -1;
        }
        json_skip_ws(c);
        if (*c->p == ',') {
            c->p++;
            continue;
        }
        if (*c->p == ']') {
            c->p++;
            return 0;
        }
        return -1;
    }
}

typedef struct {
    IntVec *classes;
    size_t num_classes;
    size_t cap_classes;
} ClassesList;

static void classes_free(ClassesList *cl) {
    for (size_t i = 0; i < cl->num_classes; ++i) {
        vec_free(&cl->classes[i]);
    }
    free(cl->classes);
    cl->classes = NULL;
    cl->num_classes = 0;
    cl->cap_classes = 0;
}

static int json_parse_classes(JsonCursor *c, ClassesList *cl) {
    json_skip_ws(c);
    if (*c->p != '[') {
        return -1;
    }
    c->p++;
    json_skip_ws(c);
    if (*c->p == ']') {
        c->p++;
        return -1; /* classes must be non-empty */
    }
    for (;;) {
        if (cl->num_classes == cl->cap_classes) {
            size_t nc = (cl->cap_classes == 0) ? 8 : cl->cap_classes * 2;
            IntVec *arr = (IntVec *)realloc(cl->classes, nc * sizeof(IntVec));
            if (!arr) {
                return -1;
            }
            cl->classes = arr;
            cl->cap_classes = nc;
        }
        IntVec *cur = &cl->classes[cl->num_classes];
        vec_init(cur);
        cl->num_classes++;
        if (json_parse_int_array(c, cur) != 0) {
            return -1;
        }
        json_skip_ws(c);
        if (*c->p == ',') {
            c->p++;
            continue;
        }
        if (*c->p == ']') {
            c->p++;
            return 0;
        }
        return -1;
    }
}

static int build_coloring_from_classes(const ClassesList *cl, int has_json_n, long json_n, IntVec *out) {
    long max_elem = 0;
    for (size_t ci = 0; ci < cl->num_classes; ++ci) {
        const IntVec *cls = &cl->classes[ci];
        for (size_t j = 0; j < cls->len; ++j) {
            int elem = cls->data[j];
            if (elem < 1) {
                fprintf(stderr, "INVALID_INPUT: invalid element %d in JSON 'classes'\n", elem);
                return -1;
            }
            if ((long)elem > max_elem) {
                max_elem = elem;
            }
        }
    }
    long n = has_json_n ? json_n : max_elem;
    if (n < 1 || max_elem > n) {
        fprintf(stderr, "INVALID_INPUT: invalid element range in JSON 'classes' (max=%ld, N=%ld)\n", max_elem, n);
        return -1;
    }
    int *assign = (int *)calloc((size_t)(n + 1), sizeof(int));
    if (!assign) {
        fprintf(stderr, "INVALID_INPUT: out of memory building classes\n");
        return -1;
    }
    for (size_t ci = 0; ci < cl->num_classes; ++ci) {
        const IntVec *cls = &cl->classes[ci];
        int color = (int)(ci + 1);
        for (size_t j = 0; j < cls->len; ++j) {
            int elem = cls->data[j];
            if (assign[elem] != 0) {
                fprintf(stderr, "INVALID_INPUT: duplicate element %d in JSON 'classes'\n", elem);
                free(assign);
                return -1;
            }
            assign[elem] = color;
        }
    }
    for (long k = 1; k <= n; ++k) {
        if (assign[k] == 0) {
            fprintf(stderr, "INVALID_INPUT: element %ld missing from JSON 'classes'\n", k);
            free(assign);
            return -1;
        }
        if (vec_push(out, assign[k]) != 0) {
            free(assign);
            return -1;
        }
    }
    free(assign);
    return 0;
}

static int parse_json_file(const char *raw, int max_colors, IntVec *out) {
    JsonCursor cur = { raw };
    json_skip_ws(&cur);
    if (*cur.p != '{') {
        fprintf(stderr, "INVALID_INPUT: JSON root must be an object\n");
        return -1;
    }
    cur.p++;

    int has_n = 0;
    long json_n = 0;
    int has_colors = 0;
    long json_colors = 0;
    int has_coloring = 0;
    IntVec arr_coloring;
    vec_init(&arr_coloring);
    int has_classes = 0;
    ClassesList cl = { NULL, 0, 0 };

    json_skip_ws(&cur);
    if (*cur.p == '}') {
        cur.p++;
    } else {
        for (;;) {
            char *key = NULL;
            if (json_parse_string(&cur, &key) != 0) {
                fprintf(stderr, "INVALID_INPUT: malformed JSON key\n");
                vec_free(&arr_coloring);
                classes_free(&cl);
                return -1;
            }
            json_skip_ws(&cur);
            if (*cur.p != ':') {
                fprintf(stderr, "INVALID_INPUT: expected ':' after JSON key\n");
                free(key);
                vec_free(&arr_coloring);
                classes_free(&cl);
                return -1;
            }
            cur.p++;

            int ok = 0;
            if (strcmp(key, "N") == 0) {
                has_n = 1;
                ok = (json_parse_strict_int(&cur, &json_n) == 0 && json_n >= 1);
                if (!ok) {
                    fprintf(stderr, "INVALID_INPUT: invalid JSON 'N'\n");
                }
            } else if (strcmp(key, "colors") == 0) {
                has_colors = 1;
                ok = (json_parse_strict_int(&cur, &json_colors) == 0 && json_colors >= 1);
                if (!ok) {
                    fprintf(stderr, "INVALID_INPUT: invalid JSON 'colors'\n");
                }
            } else if (strcmp(key, "coloring") == 0) {
                has_coloring = 1;
                vec_free(&arr_coloring);
                vec_init(&arr_coloring);
                ok = (json_parse_int_array(&cur, &arr_coloring) == 0);
                if (!ok) {
                    fprintf(stderr, "INVALID_INPUT: invalid JSON 'coloring' array\n");
                }
            } else if (strcmp(key, "classes") == 0) {
                has_classes = 1;
                classes_free(&cl);
                ok = (json_parse_classes(&cur, &cl) == 0);
                if (!ok) {
                    fprintf(stderr, "INVALID_INPUT: invalid JSON 'classes' array\n");
                }
            } else {
                ok = (json_skip_value(&cur, 0) == 0);
                if (!ok) {
                    fprintf(stderr, "INVALID_INPUT: malformed JSON value for key '%s'\n", key);
                }
            }
            free(key);
            if (!ok) {
                vec_free(&arr_coloring);
                classes_free(&cl);
                return -1;
            }

            json_skip_ws(&cur);
            if (*cur.p == ',') {
                cur.p++;
                continue;
            }
            if (*cur.p == '}') {
                cur.p++;
                break;
            }
            fprintf(stderr, "INVALID_INPUT: malformed JSON object syntax\n");
            vec_free(&arr_coloring);
            classes_free(&cl);
            return -1;
        }
    }

    json_skip_ws(&cur);
    if (*cur.p != '\0') {
        fprintf(stderr, "INVALID_INPUT: trailing data after JSON object\n");
        vec_free(&arr_coloring);
        classes_free(&cl);
        return -1;
    }

    if (has_colors && json_colors > max_colors) {
        fprintf(stderr, "INVALID_INPUT: JSON 'colors'=%ld exceeds --max-colors=%d\n", json_colors, max_colors);
        vec_free(&arr_coloring);
        classes_free(&cl);
        return -1;
    }

    if (!has_coloring && !has_classes) {
        fprintf(stderr, "INVALID_INPUT: JSON must contain 'coloring' or 'classes'\n");
        vec_free(&arr_coloring);
        classes_free(&cl);
        return -1;
    }

    IntVec cls_coloring;
    vec_init(&cls_coloring);
    size_t num_json_classes = cl.num_classes;
    if (has_classes) {
        if (build_coloring_from_classes(&cl, has_n, json_n, &cls_coloring) != 0) {
            vec_free(&arr_coloring);
            vec_free(&cls_coloring);
            classes_free(&cl);
            return -1;
        }
    }
    classes_free(&cl);

    int effective_max = max_colors;
    if (has_colors && json_colors < effective_max) {
        effective_max = (int)json_colors;
    }
    if (has_classes && num_json_classes > (size_t)effective_max) {
        fprintf(stderr, "INVALID_INPUT: JSON 'classes' has %zu classes, exceeding max %d\n",
                num_json_classes, effective_max);
        vec_free(&arr_coloring);
        vec_free(&cls_coloring);
        return -1;
    }

    if (has_coloring && has_classes) {
        if (arr_coloring.len != cls_coloring.len ||
            memcmp(arr_coloring.data, cls_coloring.data, arr_coloring.len * sizeof(int)) != 0) {
            fprintf(stderr, "INVALID_INPUT: JSON 'coloring' and 'classes' disagree\n");
            vec_free(&arr_coloring);
            vec_free(&cls_coloring);
            return -1;
        }
    }

    if (has_coloring) {
        *out = arr_coloring;
        vec_free(&cls_coloring);
    } else {
        *out = cls_coloring;
    }

    if (out->len < 1) {
        fprintf(stderr, "INVALID_INPUT: coloring cannot be empty (N >= 1 required)\n");
        return -1;
    }
    if (has_n && (long)out->len != json_n) {
        fprintf(stderr, "INVALID_INPUT: length mismatch: JSON 'N'=%ld vs coloring length %zu\n",
                json_n, out->len);
        return -1;
    }

    for (size_t i = 0; i < out->len; ++i) {
        int c = out->data[i];
        if (c < 1 || c > effective_max) {
            fprintf(stderr, "INVALID_INPUT: color out of range at position %zu: %d not in {1..%d}\n",
                    i + 1, c, effective_max);
            return -1;
        }
    }
    return 0;
}

static int is_txt_sep(unsigned char ch) {
    return isspace(ch) || ch == ',';
}

static int parse_text_file(const char *raw, int max_colors, IntVec *out, const char **fmt_out) {
    const char *p = raw;
    size_t token_count = 0;
    const char *first_tok_start = NULL;
    size_t first_tok_len = 0;

    while (*p != '\0') {
        while (*p != '\0' && is_txt_sep((unsigned char)*p)) {
            p++;
        }
        if (*p == '\0') {
            break;
        }
        const char *tok_start = p;
        while (*p != '\0' && !is_txt_sep((unsigned char)*p)) {
            p++;
        }
        size_t tok_len = (size_t)(p - tok_start);
        token_count++;
        if (token_count == 1) {
            first_tok_start = tok_start;
            first_tok_len = tok_len;
        }
    }

    if (token_count == 0) {
        fprintf(stderr, "INVALID_INPUT: input file is empty\n");
        return -1;
    }

    int is_digit_string = 0;
    if (token_count == 1 && first_tok_len > 1 && max_colors <= 9) {
        is_digit_string = 1;
        for (size_t i = 0; i < first_tok_len; ++i) {
            if (!isdigit((unsigned char)first_tok_start[i])) {
                is_digit_string = 0;
                break;
            }
        }
    }

    if (is_digit_string) {
        for (size_t i = 0; i < first_tok_len; ++i) {
            int col = first_tok_start[i] - '0';
            if (vec_push(out, col) != 0) {
                fprintf(stderr, "INVALID_INPUT: out of memory\n");
                return -1;
            }
        }
        *fmt_out = "txt-digits";
    } else {
        p = raw;
        size_t idx = 0;
        while (*p != '\0') {
            while (*p != '\0' && is_txt_sep((unsigned char)*p)) {
                p++;
            }
            if (*p == '\0') {
                break;
            }
            const char *tok_start = p;
            while (*p != '\0' && !is_txt_sep((unsigned char)*p)) {
                p++;
            }
            size_t tok_len = (size_t)(p - tok_start);
            idx++;
            if (tok_len >= 64) {
                fprintf(stderr, "INVALID_INPUT: token #%zu too long\n", idx);
                return -1;
            }
            char tmp[64];
            memcpy(tmp, tok_start, tok_len);
            tmp[tok_len] = '\0';
            long val = 0;
            if (parse_long_strict(tmp, &val) != 0) {
                fprintf(stderr, "INVALID_INPUT: non-integer token #%zu: '%s'\n", idx, tmp);
                return -1;
            }
            if (val < INT_MIN || val > INT_MAX) {
                fprintf(stderr, "INVALID_INPUT: integer out of range at token #%zu\n", idx);
                return -1;
            }
            if (vec_push(out, (int)val) != 0) {
                fprintf(stderr, "INVALID_INPUT: out of memory\n");
                return -1;
            }
        }
        *fmt_out = "txt-ints";
    }

    if (out->len < 1) {
        fprintf(stderr, "INVALID_INPUT: coloring cannot be empty (N >= 1 required)\n");
        return -1;
    }

    for (size_t i = 0; i < out->len; ++i) {
        int c = out->data[i];
        if (c < 1 || c > max_colors) {
            fprintf(stderr, "INVALID_INPUT: color out of range at position %zu: %d not in {1..%d}\n",
                    i + 1, c, max_colors);
            return -1;
        }
    }
    return 0;
}

static void print_usage(const char *prog) {
    fprintf(stderr, "Usage: %s <path> [--max-colors K] [--expected-n N] [--count-all]\n", prog);
}

int main(int argc, char **argv) {
    const char *path = NULL;
    int max_colors = 6;
    int has_expected_n = 0;
    long expected_n = 0;
    int count_all = 0;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            print_usage(argv[0]);
            return 0;
        } else if (strcmp(argv[i], "--count-all") == 0) {
            count_all = 1;
        } else if (strcmp(argv[i], "--max-colors") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "ERROR: --max-colors requires an argument\n");
                return 2;
            }
            long v = 0;
            if (parse_long_strict(argv[++i], &v) != 0 || v < 1 || v > 1000000) {
                fprintf(stderr, "ERROR: invalid --max-colors value\n");
                return 2;
            }
            max_colors = (int)v;
        } else if (strcmp(argv[i], "--expected-n") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "ERROR: --expected-n requires an argument\n");
                return 2;
            }
            long v = 0;
            if (parse_long_strict(argv[++i], &v) != 0 || v < 1) {
                fprintf(stderr, "ERROR: invalid --expected-n value\n");
                return 2;
            }
            has_expected_n = 1;
            expected_n = v;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "ERROR: unknown option '%s'\n", argv[i]);
            return 2;
        } else {
            if (path != NULL) {
                fprintf(stderr, "ERROR: multiple input paths provided\n");
                return 2;
            }
            path = argv[i];
        }
    }

    if (!path) {
        print_usage(argv[0]);
        return 2;
    }

    size_t raw_len = 0;
    char *raw = read_entire_file(path, &raw_len);
    if (!raw) {
        return 2;
    }
    (void)raw_len;

    const char *trim = raw;
    while (*trim != '\0' && isspace((unsigned char)*trim)) {
        trim++;
    }

    IntVec coloring;
    vec_init(&coloring);
    const char *fmt = "json";
    int parse_rc;
    if (ends_with_json_ci(path) || *trim == '{') {
        fmt = "json";
        parse_rc = parse_json_file(raw, max_colors, &coloring);
    } else {
        parse_rc = parse_text_file(raw, max_colors, &coloring, &fmt);
    }
    free(raw);

    if (parse_rc != 0) {
        vec_free(&coloring);
        return 2;
    }

    long n = (long)coloring.len;
    if (has_expected_n && n != expected_n) {
        fprintf(stderr, "INVALID_INPUT: length mismatch: expected N=%ld, got N=%ld\n",
                expected_n, n);
        vec_free(&coloring);
        return 2;
    }

    /* 1-indexed copy c[1..n] so all Schur indices match mathematical notation directly. */
    int *c = (int *)malloc((size_t)(n + 1) * sizeof(int));
    if (!c) {
        fprintf(stderr, "INVALID_INPUT: out of memory allocating 1-indexed array\n");
        vec_free(&coloring);
        return 2;
    }
    c[0] = 0;
    memcpy(c + 1, coloring.data, (size_t)n * sizeof(int));

    int *used = (int *)calloc((size_t)(max_colors + 1), sizeof(int));
    int used_count = 0;
    if (used) {
        for (long i = 1; i <= n; ++i) {
            if (!used[c[i]]) {
                used[c[i]] = 1;
                used_count++;
            }
        }
        free(used);
    }
    vec_free(&coloring);

    long conflicts = 0;
    long first_x = 0, first_y = 0, first_z = 0;
    int first_col = 0;

    for (long x = 1; x <= n / 2; ++x) {
        int cx = c[x];
        for (long y = x; y <= n - x; ++y) {
            if (c[y] == cx && c[x + y] == cx) {
                conflicts++;
                if (first_x == 0) {
                    first_x = x;
                    first_y = y;
                    first_z = x + y;
                    first_col = cx;
                    if (!count_all) {
                        goto done_check;
                    }
                }
            }
        }
    }

done_check:
    free(c);

    if (conflicts == 0) {
        printf("VALID: N=%ld max_colors=%d used_colors=%d format=%s conflicts=0\n",
               n, max_colors, used_count, fmt);
        return 0;
    }

    if (count_all) {
        printf("CONFLICT: N=%ld max_colors=%d format=%s first=(%ld, %ld, %ld, color=%d) total_conflicts=%ld\n",
               n, max_colors, fmt, first_x, first_y, first_z, first_col, conflicts);
    } else {
        printf("CONFLICT: N=%ld max_colors=%d format=%s first=(%ld, %ld, %ld, color=%d) conflicts>=1\n",
               n, max_colors, fmt, first_x, first_y, first_z, first_col);
    }
    return 1;
}
