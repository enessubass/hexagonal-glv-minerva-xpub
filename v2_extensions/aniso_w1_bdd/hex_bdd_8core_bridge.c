/*
 * Wall 1 — 8-Çekirdekli C11 Paralel BDD-with-Predicate Kuyruk Enumeratörü
 * (`libhex_bdd_8core_bridge.dylib`)
 *
 * `smash4` Motor 1'in (`bdd_predicate_enum_solve`) 8-çekirdek pthreads yükseltmesi:
 *   1) MAX_DIM = 512 (M <= 250 imza desteği -> 2.5-bit, 2.0-bit ve 1.5-bit tam uyumlu!)
 *   2) Babai-merkezli koordinat kaydırması (dc[j] = c[j] - c_base[j], y_res = y - R*c_base):
 *      sıfır olmayan seyrek `dc` atlamasıyla sayısal kararlılık + ~4-5x hızlı Babai kaldırma!
 *   3) Dinamik çok-seviyeli Root-Node Sharding + Best-First (artan rho^2) sıralama +
 *      8-çekirdek pthreads atomic work-stealing ile L1-önbellek yerel `R_tail` üzerinde
 *      eşzamanlı Schnorr-Euchner DFS!
 *   4) Sıfır-`fe_inv` Jacobian `P_cand == P_master` doğrulaması + bağımsız tam
 *      `d_found * G == P_master` sertifikası + `r_tail` 36-40 (48'e kadar) desteği!
 *   5) SIFIR gizli bilgi alır — yalnızca kamusal kafes `(R, y, dd)` ve `P_master`!
 *
 * Derleme (macOS, sıfır uyarı):
 *   /usr/bin/clang -O3 -march=native -pthread -shared -fPIC -Wall -Wextra -Werror \
 *     hex_bdd_8core_bridge.c -o libhex_bdd_8core_bridge.dylib -lm
 */

#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef struct { uint64_t d[4]; } U256;

static const U256 SECP_P = {{
    0xFFFFFFFEFFFFFC2FULL, 0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL
}};
static const U256 SECP_N = {{
    0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL,
    0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL
}};
static const U256 SECP_GX = {{
    0x59F2815B16F81798ULL, 0x029BFCDB2DCE28D9ULL,
    0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL
}};
static const U256 SECP_GY = {{
    0x9C47D08FFB10D4B8ULL, 0xFD17B448A6855419ULL,
    0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL
}};
static const U256 SECP_BETA = {{
    0xC1396C28719501EEULL, 0x9CF0497512F58995ULL,
    0x6E64479EAC3434E9ULL, 0x7AE96A2B657C0710ULL
}};
static const U256 SECP_LAM = {{
    0xDF02967C1B23BD72ULL, 0x122E22EA20816678ULL,
    0xA5261C028812645AULL, 0x5363AD4CC05C30E0ULL
}};
static const uint64_t SOLINAS_K = 0x1000003D1ULL;

/* ============================================================================
 * 1. 256-Bit secp256k1 Alan, Skaler ve Sıfır-fe_inv Jacobian Aritmetiği
 * ============================================================================ */

static inline bool u256_is_zero(const U256 *a) {
    return (a->d[0] | a->d[1] | a->d[2] | a->d[3]) == 0ULL;
}
static inline bool u256_eq(const U256 *a, const U256 *b) {
    return a->d[0] == b->d[0] && a->d[1] == b->d[1] &&
           a->d[2] == b->d[2] && a->d[3] == b->d[3];
}
static inline int u256_cmp(const U256 *a, const U256 *b) {
    if (a->d[3] != b->d[3]) return (a->d[3] < b->d[3]) ? -1 : 1;
    if (a->d[2] != b->d[2]) return (a->d[2] < b->d[2]) ? -1 : 1;
    if (a->d[1] != b->d[1]) return (a->d[1] < b->d[1]) ? -1 : 1;
    if (a->d[0] != b->d[0]) return (a->d[0] < b->d[0]) ? -1 : 1;
    return 0;
}
static inline uint64_t u256_add_raw(U256 *r, const U256 *a, const U256 *b) {
    u128 s = (u128)a->d[0] + b->d[0]; r->d[0] = (uint64_t)s;
    s = (u128)a->d[1] + b->d[1] + (uint64_t)(s >> 64); r->d[1] = (uint64_t)s;
    s = (u128)a->d[2] + b->d[2] + (uint64_t)(s >> 64); r->d[2] = (uint64_t)s;
    s = (u128)a->d[3] + b->d[3] + (uint64_t)(s >> 64); r->d[3] = (uint64_t)s;
    return (uint64_t)(s >> 64);
}
static inline uint64_t u256_sub_raw(U256 *r, const U256 *a, const U256 *b) {
    u128 d0 = (u128)a->d[0] - b->d[0]; r->d[0] = (uint64_t)d0; uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)a->d[1] - b->d[1] - bw; r->d[1] = (uint64_t)d1; bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)a->d[2] - b->d[2] - bw; r->d[2] = (uint64_t)d2; bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)a->d[3] - b->d[3] - bw; r->d[3] = (uint64_t)d3;
    return (uint64_t)(d3 >> 127);
}
static inline void fe_add(U256 *r, const U256 *a, const U256 *b) {
    uint64_t c = u256_add_raw(r, a, b);
    if (c || u256_cmp(r, &SECP_P) >= 0) u256_sub_raw(r, r, &SECP_P);
}
static inline void fe_sub(U256 *r, const U256 *a, const U256 *b) {
    if (u256_sub_raw(r, a, b)) u256_add_raw(r, r, &SECP_P);
}
static inline void fe_neg(U256 *r, const U256 *a) {
    if (u256_is_zero(a)) *r = *a; else u256_sub_raw(r, &SECP_P, a);
}
static inline void fe_reduce_512(U256 *r, const uint64_t t[8]) {
    u128 acc; uint64_t m[5];
    acc = (u128)t[0] + (u128)t[4] * SOLINAS_K; m[0] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[1] + (u128)t[5] * SOLINAS_K; m[1] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[2] + (u128)t[6] * SOLINAS_K; m[2] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[3] + (u128)t[7] * SOLINAS_K; m[3] = (uint64_t)acc;
    m[4] = (uint64_t)(acc >> 64);
    u128 f = (u128)m[4] * SOLINAS_K;
    acc = (u128)m[0] + (uint64_t)f; r->d[0] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[1] + (uint64_t)(f >> 64); r->d[1] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[2]; r->d[2] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[3]; r->d[3] = (uint64_t)acc;
    if (acc >> 64) {
        u128 s = (u128)r->d[0] + SOLINAS_K; r->d[0] = (uint64_t)s;
        s = (u128)r->d[1] + (uint64_t)(s >> 64); r->d[1] = (uint64_t)s;
        s = (u128)r->d[2] + (uint64_t)(s >> 64); r->d[2] = (uint64_t)s;
        r->d[3] += (uint64_t)(s >> 64);
    }
    if (u256_cmp(r, &SECP_P) >= 0) u256_sub_raw(r, r, &SECP_P);
}
static inline void fe_mul(U256 *r, const U256 *a, const U256 *b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0, ai = a->d[i];
        for (int j = 0; j < 4; j++) {
            u128 p = ai * b->d[j] + t[i + j] + carry;
            t[i + j] = (uint64_t)p; carry = p >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    fe_reduce_512(r, t);
}
static inline void fe_sq(U256 *r, const U256 *a) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0, ai = a->d[i];
        for (int j = i + 1; j < 4; j++) {
            u128 p = ai * a->d[j] + t[i + j] + carry;
            t[i + j] = (uint64_t)p; carry = p >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    uint64_t c = 0;
    for (int i = 1; i < 8; i++) { uint64_t nc = t[i] >> 63; t[i] = (t[i] << 1) | c; c = nc; }
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 sq = (u128)a->d[i] * a->d[i];
        u128 s0 = (u128)t[2 * i] + (uint64_t)sq + carry; t[2 * i] = (uint64_t)s0;
        u128 s1 = (u128)t[2 * i + 1] + (uint64_t)(sq >> 64) + (s0 >> 64); t[2 * i + 1] = (uint64_t)s1;
        carry = s1 >> 64;
    }
    fe_reduce_512(r, t);
}
static inline void fe_sq_n(U256 *r, const U256 *a, int n) {
    U256 tmp = *a;
    for (int i = 0; i < n; i++) fe_sq(&tmp, &tmp);
    *r = tmp;
}
static void fe_inv(U256 *r, const U256 *a) {
    U256 x2, x3, x6, x9, x11, x22, x44, x88, x176, x220, x223, t1;
    fe_sq(&x2, a);    fe_mul(&x2, &x2, a);
    fe_sq(&x3, &x2);  fe_mul(&x3, &x3, a);
    fe_sq_n(&x6, &x3, 3);  fe_mul(&x6, &x6, &x3);
    fe_sq_n(&x9, &x6, 3);  fe_mul(&x9, &x9, &x3);
    fe_sq_n(&x11, &x9, 2); fe_mul(&x11, &x11, &x2);
    fe_sq_n(&x22, &x11, 11); fe_mul(&x22, &x22, &x11);
    fe_sq_n(&x44, &x22, 22); fe_mul(&x44, &x44, &x22);
    fe_sq_n(&x88, &x44, 44); fe_mul(&x88, &x88, &x44);
    fe_sq_n(&x176, &x88, 88); fe_mul(&x176, &x176, &x88);
    fe_sq_n(&x220, &x176, 44); fe_mul(&x220, &x220, &x44);
    fe_sq_n(&x223, &x220, 3);  fe_mul(&x223, &x223, &x3);
    fe_sq_n(&t1, &x223, 23); fe_mul(&t1, &t1, &x22);
    fe_sq_n(&t1, &t1, 5);    fe_mul(&t1, &t1, a);
    fe_sq_n(&t1, &t1, 3);    fe_mul(&t1, &t1, &x2);
    fe_sq_n(&t1, &t1, 2);    fe_mul(r, &t1, a);
}

static inline void sc_add(U256 *r, const U256 *a, const U256 *b) {
    uint64_t c = u256_add_raw(r, a, b);
    if (c || u256_cmp(r, &SECP_N) >= 0) u256_sub_raw(r, r, &SECP_N);
}
static inline void sc_sub(U256 *r, const U256 *a, const U256 *b) {
    if (u256_sub_raw(r, a, b)) u256_add_raw(r, r, &SECP_N);
}
static inline void sc_neg(U256 *r, const U256 *a) {
    if (u256_is_zero(a)) *r = *a; else u256_sub_raw(r, &SECP_N, a);
}
static void sc_mul(U256 *r, const U256 *a, const U256 *b) {
    U256 acc = {{0,0,0,0}}, addend = *a;
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = b->d[limb];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) sc_add(&acc, &acc, &addend);
            sc_add(&addend, &addend, &addend);
        }
    }
    *r = acc;
}
static inline U256 sc_from_i64(int64_t x) {
    if (x >= 0) return (U256){{(uint64_t)x, 0, 0, 0}};
    U256 pos = {{(uint64_t)(-(x + 1)) + 1ULL, 0, 0, 0}}, neg;
    sc_neg(&neg, &pos);
    return neg;
}

typedef struct { U256 x, y; bool inf; } Point;
typedef struct { U256 X, Y, Z; } JacPoint;

static const Point POINT_INF = {{{0,0,0,0}}, {{0,0,0,0}}, true};
static Point POINT_G;
static pthread_once_t g_init_once = PTHREAD_ONCE_INIT;

static inline Point point_neg(const Point *P) {
    if (P->inf) return *P;
    Point R = *P; fe_neg(&R.y, &P->y); return R;
}
static inline Point point_phi(const Point *P) {
    if (P->inf) return *P;
    Point R; fe_mul(&R.x, &P->x, &SECP_BETA); R.y = P->y; R.inf = false; return R;
}

static Point ec_add_scalar(const Point *A, const Point *B) {
    if (A->inf) return *B;
    if (B->inf) return *A;
    U256 s, s2, rx, ry, num, den, inv;
    if (u256_eq(&A->x, &B->x)) {
        if (!u256_eq(&A->y, &B->y) || u256_is_zero(&A->y)) return POINT_INF;
        U256 x2; fe_sq(&x2, &A->x);
        fe_add(&num, &x2, &x2); fe_add(&num, &num, &x2);
        fe_add(&den, &A->y, &A->y); fe_inv(&inv, &den); fe_mul(&s, &num, &inv);
        fe_sq(&s2, &s); fe_sub(&rx, &s2, &A->x); fe_sub(&rx, &rx, &A->x);
        fe_sub(&ry, &A->x, &rx); fe_mul(&ry, &s, &ry); fe_sub(&ry, &ry, &A->y);
        return (Point){rx, ry, false};
    }
    fe_sub(&num, &B->y, &A->y); fe_sub(&den, &B->x, &A->x);
    fe_inv(&inv, &den); fe_mul(&s, &num, &inv);
    fe_sq(&s2, &s); fe_sub(&rx, &s2, &A->x); fe_sub(&rx, &rx, &B->x);
    fe_sub(&ry, &A->x, &rx); fe_mul(&ry, &s, &ry); fe_sub(&ry, &ry, &A->y);
    return (Point){rx, ry, false};
}

static void jac_double(JacPoint *R, const JacPoint *P) {
    if (u256_is_zero(&P->Z) || u256_is_zero(&P->Y)) {
        *R = (JacPoint){{{0,0,0,0}}, {{1,0,0,0}}, {{0,0,0,0}}};
        return;
    }
    U256 px = P->X, py = P->Y, pz = P->Z;
    U256 A, B, C, D, E, F, t1, t2;
    fe_sq(&A, &px);
    fe_sq(&B, &py);
    fe_sq(&C, &B);
    fe_add(&t1, &px, &B); fe_sq(&t2, &t1); fe_sub(&t2, &t2, &A); fe_sub(&t2, &t2, &C); fe_add(&D, &t2, &t2);
    fe_add(&E, &A, &A); fe_add(&E, &E, &A);
    fe_sq(&F, &E);
    fe_sub(&R->X, &F, &D); fe_sub(&R->X, &R->X, &D);
    fe_sub(&t1, &D, &R->X); fe_mul(&t2, &E, &t1);
    fe_add(&t1, &C, &C); fe_add(&t1, &t1, &t1); fe_add(&t1, &t1, &t1);
    fe_sub(&R->Y, &t2, &t1);
    fe_mul(&t1, &py, &pz); fe_add(&R->Z, &t1, &t1);
}

static void jac_add_aff(JacPoint *R, const JacPoint *P, const Point *Q) {
    if (Q->inf) { *R = *P; return; }
    if (u256_is_zero(&P->Z)) { *R = (JacPoint){Q->x, Q->y, {{1,0,0,0}}}; return; }
    U256 Z1Z1, U2, S2, H, r, HH, HHH, V, t1, t2;
    fe_sq(&Z1Z1, &P->Z);
    fe_mul(&U2, &Q->x, &Z1Z1);
    fe_mul(&t1, &P->Z, &Z1Z1);
    fe_mul(&S2, &Q->y, &t1);
    fe_sub(&H, &U2, &P->X);
    fe_sub(&r, &S2, &P->Y);
    if (u256_is_zero(&H)) {
        if (u256_is_zero(&r)) { jac_double(R, P); return; }
        *R = (JacPoint){{{0,0,0,0}}, {{1,0,0,0}}, {{0,0,0,0}}};
        return;
    }
    fe_sq(&HH, &H);
    fe_mul(&HHH, &H, &HH);
    fe_mul(&V, &P->X, &HH);
    fe_sq(&t1, &r); fe_sub(&t1, &t1, &HHH); fe_sub(&t1, &t1, &V); fe_sub(&R->X, &t1, &V);
    fe_sub(&t1, &V, &R->X); fe_mul(&t2, &r, &t1); fe_mul(&t1, &P->Y, &HHH); fe_sub(&R->Y, &t2, &t1);
    fe_mul(&R->Z, &P->Z, &H);
}

/* Sıfır-fe_inv Jacobian == Affine kontrolü */
static inline bool jac_eq_aff(const JacPoint *P, const Point *Q) {
    if (u256_is_zero(&P->Z)) return Q->inf;
    if (Q->inf) return false;
    U256 z2, z3, qx, qy;
    fe_sq(&z2, &P->Z);
    fe_mul(&qx, &Q->x, &z2);
    if (!u256_eq(&P->X, &qx)) return false;
    fe_mul(&z3, &z2, &P->Z);
    fe_mul(&qy, &Q->y, &z3);
    return u256_eq(&P->Y, &qy);
}

static Point ec_scalar_mul(const U256 *k, const Point *P) {
    JacPoint R = {{{0,0,0,0}}, {{1,0,0,0}}, {{0,0,0,0}}};
    Point win[16];
    win[0] = POINT_INF;
    win[1] = *P;
    for (int i = 2; i < 16; i++) win[i] = ec_add_scalar(&win[i - 1], P);
    for (int limb = 3; limb >= 0; limb--) {
        uint64_t w = k->d[limb];
        for (int shift = 60; shift >= 0; shift -= 4) {
            if (!u256_is_zero(&R.Z)) {
                jac_double(&R, &R); jac_double(&R, &R);
                jac_double(&R, &R); jac_double(&R, &R);
            }
            int nib = (int)((w >> shift) & 0xFULL);
            if (nib) jac_add_aff(&R, &R, &win[nib]);
        }
    }
    if (u256_is_zero(&R.Z)) return POINT_INF;
    U256 zinv, z2, z3, ax, ay;
    fe_inv(&zinv, &R.Z); fe_sq(&z2, &zinv); fe_mul(&z3, &z2, &zinv);
    fe_mul(&ax, &R.X, &z2); fe_mul(&ay, &R.Y, &z3);
    return (Point){ax, ay, false};
}

static void bridge_init_impl(void) {
    POINT_G = (Point){SECP_GX, SECP_GY, false};
    Point lamG = ec_scalar_mul(&SECP_LAM, &POINT_G);
    Point phiG = point_phi(&POINT_G);
    assert(!lamG.inf && u256_eq(&lamG.x, &phiG.x) && u256_eq(&lamG.y, &phiG.y));
}

static void bridge_init(void) {
    pthread_once(&g_init_once, bridge_init_impl);
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

/* ============================================================================
 * 2. 8-Çekirdekli Root-Node Sharded Schnorr-Euchner BDD-Predicate Motoru
 * ============================================================================ */

enum {
    MAX_DIM = 512,
    MAX_TAIL = 48,
    MAX_SPLIT_DEPTH = 8,
    MAX_PREFIX_TASKS = 8192,
    NODE_FLUSH_MASK = 4095
};

typedef struct {
    int8_t  dc[MAX_SPLIT_DEPTH];
    double  rho2;
} PrefixTask;

static int cmp_prefix_task(const void *a, const void *b) {
    const PrefixTask *pa = (const PrefixTask *)a;
    const PrefixTask *pb = (const PrefixTask *)b;
    if (pa->rho2 < pb->rho2) return -1;
    if (pa->rho2 > pb->rho2) return 1;
    return 0;
}

typedef struct {
    int D;
    const double *R;          /* D*D row-major upper triangular */
    double y_res[MAX_DIM];    /* Babai-merkezli: y_res = y - R * c_base */
    int64_t c_base[MAX_DIM];
    Point P_base;
    Point P_pos[MAX_DIM];
    Point P_neg[MAX_DIM];
    Point P_master;
    U256  dd[MAX_DIM];
    U256  d_base;

    /* Mevcut (r_tail, stage) turu için L1-önbellek yerel kuyruk verisi */
    int r_tail;
    int s;                    /* D - r_tail */
    int d_split;
    double R_tail[MAX_TAIL][MAX_TAIL];
    double y_tail[MAX_TAIL];
    double bound[MAX_TAIL];   /* bound[depth] for depth = 0..r_tail-1 (0 = kuyruk başı D-1) */
    double R2_full;
    uint64_t max_nodes;

    /* Dinamik Root-Node Sharding görev kuyruğu */
    PrefixTask *tasks;
    size_t n_tasks;
    atomic_size_t next_task;

    /* Paylaşılan atomik sayaçlar ve sonuç */
    atomic_int found;
    atomic_uint_fast64_t shared_nodes;
    atomic_uint_fast64_t shared_leaves;
    atomic_uint_fast64_t shared_ec;
    pthread_mutex_t res_mtx;
    U256 d_found;
} SharedEnumCtx;

typedef struct {
    SharedEnumCtx *shared;
    int tid;
    int64_t dc_cur[MAX_DIM];
    int nz_tail[MAX_TAIL];
    int n_nz_tail;
    uint64_t local_nodes;
    uint64_t local_nodes_pending;
    uint64_t local_leaves;
    uint64_t local_ec;
    bool aborted;
} WorkerState;

static inline bool worker_check_budget(WorkerState *ws) {
    if (atomic_load_explicit(&ws->shared->found, memory_order_relaxed)) {
        ws->aborted = true;
        return true;
    }
    ws->local_nodes++;
    ws->local_nodes_pending++;
    if ((ws->local_nodes_pending & NODE_FLUSH_MASK) == 0ULL) {
        uint64_t prev = atomic_fetch_add_explicit(
            &ws->shared->shared_nodes, ws->local_nodes_pending, memory_order_relaxed
        );
        uint64_t cur = prev + ws->local_nodes_pending;
        ws->local_nodes_pending = 0;
        if (cur >= ws->shared->max_nodes) {
            ws->aborted = true;
            return true;
        }
    }
    return false;
}

static void worker_check_leaf(WorkerState *ws, double rho2_tail) {
    SharedEnumCtx *sh = ws->shared;
    ws->local_leaves++;
    const int D = sh->D;
    const int s = sh->s;
    const double *R = sh->R;
    const double *y_res = sh->y_res;
    int64_t *dc = ws->dc_cur;

    /* Kuyruktaki sıfır-olmayan indeks listesi (genellikle <= 8-12 öğe!) */
    int n_nz = 0;
    for (int m = s; m < D; m++) {
        if (dc[m] != 0) ws->nz_tail[n_nz++] = m;
    }

    /* 1) Seyrek Babai kaldırma (j = s-1 .. 0) + erken tam-norm kesmesi! */
    double rho2 = rho2_tail;
    const double R2_full = sh->R2_full;
    int nz_lift[MAX_DIM];
    int n_nz_lift = 0;

    for (int j = s - 1; j >= 0; j--) {
        const double *Rj = R + j * D;
        double sum = 0.0;
        for (int k = 0; k < n_nz; k++) {
            int m = ws->nz_tail[k];
            sum += Rj[m] * (double)dc[m];
        }
        for (int k = 0; k < n_nz_lift; k++) {
            int m = nz_lift[k];
            sum += Rj[m] * (double)dc[m];
        }
        double rem = y_res[j] - sum;
        double rjj = Rj[j];
        int64_t dcj = (int64_t)llround(rem / rjj);
        double err = rem - (double)dcj * rjj;
        rho2 += err * err;
        if (rho2 > R2_full) return;
        dc[j] = dcj;
        if (dcj != 0) nz_lift[n_nz_lift++] = j;
    }

    /* 2) Sıfır-fe_inv Jacobian EC Predicate (yalnızca sıfır-olmayan dc indeksleri!) */
    ws->local_ec++;
    JacPoint J = {
        sh->P_base.x,
        sh->P_base.y,
        sh->P_base.inf ? (U256){{0,0,0,0}} : (U256){{1,0,0,0}}
    };

    for (int pass = 0; pass < 2; pass++) {
        const int *idx_arr = (pass == 0) ? ws->nz_tail : nz_lift;
        int cnt = (pass == 0) ? n_nz : n_nz_lift;
        for (int k = 0; k < cnt; k++) {
            int j = idx_arr[k];
            int64_t v = dc[j];
            if (v == 1) {
                jac_add_aff(&J, &J, &sh->P_pos[j]);
            } else if (v == -1) {
                jac_add_aff(&J, &J, &sh->P_neg[j]);
            } else if (v > 0 && v <= 4) {
                for (int t = 0; t < v; t++) jac_add_aff(&J, &J, &sh->P_pos[j]);
            } else if (v < 0 && v >= -4) {
                for (int t = 0; t < -v; t++) jac_add_aff(&J, &J, &sh->P_neg[j]);
            } else {
                U256 sc = sc_from_i64(v), prod;
                sc_mul(&prod, &sc, &sh->dd[j]);
                Point tmp = ec_scalar_mul(&prod, &POINT_G);
                jac_add_aff(&J, &J, &tmp);
            }
        }
    }

    if (jac_eq_aff(&J, &sh->P_master)) {
        /* 3) Bağımsız tam 256-bit skaler hesabı + d_found * G == P_master doğrulaması! */
        U256 d_cand = sh->d_base;
        for (int pass = 0; pass < 2; pass++) {
            const int *idx_arr = (pass == 0) ? ws->nz_tail : nz_lift;
            int cnt = (pass == 0) ? n_nz : n_nz_lift;
            for (int k = 0; k < cnt; k++) {
                int j = idx_arr[k];
                int64_t v = dc[j];
                if (v == 1) sc_add(&d_cand, &d_cand, &sh->dd[j]);
                else if (v == -1) sc_sub(&d_cand, &d_cand, &sh->dd[j]);
                else {
                    U256 sc = sc_from_i64(v), prod;
                    sc_mul(&prod, &sc, &sh->dd[j]);
                    sc_add(&d_cand, &d_cand, &prod);
                }
            }
        }
        Point chk = ec_scalar_mul(&d_cand, &POINT_G);
        if (!chk.inf && u256_eq(&chk.x, &sh->P_master.x) && u256_eq(&chk.y, &sh->P_master.y)) {
            pthread_mutex_lock(&sh->res_mtx);
            if (!atomic_load_explicit(&sh->found, memory_order_relaxed)) {
                sh->d_found = d_cand;
                atomic_store_explicit(&sh->found, 1, memory_order_release);
            }
            pthread_mutex_unlock(&sh->res_mtx);
            ws->aborted = true;
        }
    }
}

/* L1-önbellek yerel kuyruk Schnorr-Euchner DFS: loc in [0, r_tail - 1], 0 == index s */
static void worker_se_dfs(WorkerState *ws, int loc, double rho2_above) {
    if (ws->aborted || worker_check_budget(ws)) return;

    const SharedEnumCtx *sh = ws->shared;
    const int r_tail = sh->r_tail;
    const int s = sh->s;
    const double *Rrow = sh->R_tail[loc];
    int64_t *dc_tail = ws->dc_cur + s;

    double sum = 0.0;
    for (int m = loc + 1; m < r_tail; m++) {
        sum += Rrow[m] * (double)dc_tail[m];
    }
    double rem = sh->y_tail[loc] - sum;
    double rjj = Rrow[loc];
    double center = rem / rjj;
    int64_t c0 = (int64_t)llround(center);
    int64_t step_dir = (center >= (double)c0) ? 1 : -1;
    double bnd = sh->bound[r_tail - 1 - loc];

    for (int64_t k = 0; ; k++) {
        int64_t cand;
        if (k == 0) {
            cand = c0;
        } else {
            int64_t mag = (k + 1) >> 1;
            cand = (k & 1) ? (c0 + step_dir * mag) : (c0 - step_dir * mag);
        }
        double err = rem - (double)cand * rjj;
        double rho2 = rho2_above + err * err;
        if (rho2 > bnd) break;
        dc_tail[loc] = cand;
        if (loc == 0) {
            worker_check_leaf(ws, rho2);
            if (ws->aborted) return;
        } else {
            worker_se_dfs(ws, loc - 1, rho2);
            if (ws->aborted) return;
        }
    }
}

static void *worker_thread_main(void *arg) {
    WorkerState *ws = (WorkerState *)arg;
    SharedEnumCtx *sh = ws->shared;
    const int r_tail = sh->r_tail;
    const int s = sh->s;
    const int d_split = sh->d_split;
    const int start_loc = r_tail - 1 - d_split;

    for (;;) {
        if (ws->aborted || atomic_load_explicit(&sh->found, memory_order_relaxed)) break;
        size_t tidx = atomic_fetch_add_explicit(&sh->next_task, 1, memory_order_relaxed);
        if (tidx >= sh->n_tasks) break;

        const PrefixTask *pt = &sh->tasks[tidx];
        for (int depth = 0; depth < d_split; depth++) {
            ws->dc_cur[s + (r_tail - 1 - depth)] = (int64_t)pt->dc[depth];
        }
        worker_se_dfs(ws, start_loc, pt->rho2);
    }

    if (ws->local_nodes_pending > 0) {
        atomic_fetch_add_explicit(&sh->shared_nodes, ws->local_nodes_pending, memory_order_relaxed);
        ws->local_nodes_pending = 0;
    }
    atomic_fetch_add_explicit(&sh->shared_leaves, ws->local_leaves, memory_order_relaxed);
    atomic_fetch_add_explicit(&sh->shared_ec, ws->local_ec, memory_order_relaxed);
    return NULL;
}

/* Dinamik Root-Node Sharding: üst d_split seviyeyi genişletir ve artan rho^2 ile sıralar */
static size_t build_prefix_tasks(SharedEnumCtx *sh, int target_tasks, PrefixTask *buf_a, PrefixTask *buf_b) {
    const int r_tail = sh->r_tail;
    int max_depth = r_tail - 6;
    if (max_depth > MAX_SPLIT_DEPTH) max_depth = MAX_SPLIT_DEPTH;
    if (max_depth < 1) max_depth = 1;

    PrefixTask *cur = buf_a;
    PrefixTask *nxt = buf_b;
    size_t cur_n = 1;
    memset(&cur[0], 0, sizeof(PrefixTask));
    int achieved_depth = 0;

    for (int depth = 0; depth < max_depth; depth++) {
        int loc = r_tail - 1 - depth;
        const double *Rrow = sh->R_tail[loc];
        double bnd = sh->bound[depth];
        size_t nxt_n = 0;
        bool overflow = false;

        for (size_t i = 0; i < cur_n; i++) {
            double sum = 0.0;
            for (int d_prev = 0; d_prev < depth; d_prev++) {
                int m = r_tail - 1 - d_prev;
                sum += Rrow[m] * (double)cur[i].dc[d_prev];
            }
            double rem = sh->y_tail[loc] - sum;
            double rjj = Rrow[loc];
            double center = rem / rjj;
            int64_t c0 = (int64_t)llround(center);
            int64_t step_dir = (center >= (double)c0) ? 1 : -1;

            for (int64_t k = 0; ; k++) {
                int64_t cand;
                if (k == 0) cand = c0;
                else {
                    int64_t mag = (k + 1) >> 1;
                    cand = (k & 1) ? (c0 + step_dir * mag) : (c0 - step_dir * mag);
                }
                double err = rem - (double)cand * rjj;
                double rho2 = cur[i].rho2 + err * err;
                if (rho2 > bnd) break;
                if (cand < -120 || cand > 120) continue;
                if (nxt_n >= MAX_PREFIX_TASKS) {
                    overflow = true;
                    break;
                }
                nxt[nxt_n] = cur[i];
                nxt[nxt_n].dc[depth] = (int8_t)cand;
                nxt[nxt_n].rho2 = rho2;
                nxt_n++;
            }
            if (overflow) break;
        }

        if (overflow && achieved_depth > 0) {
            /* Önceki derinlik tamdı; taşma riski olmadan mevcut derinlikte kal */
            break;
        }
        PrefixTask *tmp = cur; cur = nxt; nxt = tmp;
        cur_n = nxt_n;
        achieved_depth = depth + 1;
        if (cur_n == 0 || (int)cur_n >= target_tasks) break;
    }

    sh->d_split = achieved_depth;
    if (cur_n > 1) {
        qsort(cur, cur_n, sizeof(PrefixTask), cmp_prefix_task);
    }
    if (cur != buf_a) {
        memcpy(buf_a, cur, cur_n * sizeof(PrefixTask));
    }
    sh->tasks = buf_a;
    sh->n_tasks = cur_n;
    return cur_n;
}

/* ============================================================================
 * 3. Kamusal C API (Python/Sage ctypes)
 * ============================================================================ */

int bdd_predicate_enum_solve_mt(
    int D,
    const double *R_flat,       /* D*D row-major upper triangular (R_jj > 0) */
    const double *y_vec,        /* D */
    const uint64_t *dd_limbs,   /* D*4 little-endian limbs of B0[j, 2M] mod n */
    const uint64_t *half_n_limbs,
    const uint64_t *pm_x_limbs,
    const uint64_t *pm_y_limbs,
    int r_tail,
    uint64_t max_nodes_per_round,
    int n_threads,
    uint64_t *d_out_limbs,      /* 4 limbs output */
    uint64_t *stats_out         /* [nodes, leaves, ec_checks, round_hit, elapsed_us, last_tasks] */
) {
    bridge_init();
    if (D <= 0 || D > MAX_DIM) return 0;
    if (r_tail < 8) r_tail = 8;
    if (r_tail > MAX_TAIL) r_tail = MAX_TAIL;
    if (r_tail > D) r_tail = D;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;

    double t0 = now_ms();
    SharedEnumCtx *sh = (SharedEnumCtx *)calloc(1, sizeof(SharedEnumCtx));
    if (!sh) return 0;
    sh->D = D;
    sh->R = R_flat;
    pthread_mutex_init(&sh->res_mtx, NULL);
    atomic_init(&sh->found, 0);

    for (int i = 0; i < 4; i++) {
        sh->P_master.x.d[i] = pm_x_limbs[i];
        sh->P_master.y.d[i] = pm_y_limbs[i];
    }
    sh->P_master.inf = false;

    for (int j = 0; j < D; j++) {
        for (int k = 0; k < 4; k++) sh->dd[j].d[k] = dd_limbs[j * 4 + k];
        sh->P_pos[j] = ec_scalar_mul(&sh->dd[j], &POINT_G);
        sh->P_neg[j] = point_neg(&sh->P_pos[j]);
    }

    /* 1) Temel Babai Nearest Plane (c_base, d_base, P_base) + y_res = y - R * c_base */
    for (int j = D - 1; j >= 0; j--) {
        const double *Rj = R_flat + j * D;
        double sum = 0.0;
        for (int m = j + 1; m < D; m++) sum += Rj[m] * (double)sh->c_base[m];
        sh->c_base[j] = (int64_t)llround((y_vec[j] - sum) / Rj[j]);
    }
    for (int j = 0; j < D; j++) {
        const double *Rj = R_flat + j * D;
        double sum = 0.0;
        for (int m = j; m < D; m++) sum += Rj[m] * (double)sh->c_base[m];
        sh->y_res[j] = y_vec[j] - sum;
    }

    U256 d_base;
    for (int k = 0; k < 4; k++) d_base.d[k] = half_n_limbs[k];
    for (int j = 0; j < D; j++) {
        if (sh->c_base[j] == 0) continue;
        U256 sc = sc_from_i64(sh->c_base[j]), prod;
        sc_mul(&prod, &sc, &sh->dd[j]);
        sc_add(&d_base, &d_base, &prod);
    }
    sh->d_base = d_base;
    sh->P_base = ec_scalar_mul(&d_base, &POINT_G);

    /* Hemen temel Babai kontrolü! */
    if (!sh->P_base.inf && u256_eq(&sh->P_base.x, &sh->P_master.x) && u256_eq(&sh->P_base.y, &sh->P_master.y)) {
        for (int k = 0; k < 4; k++) d_out_limbs[k] = d_base.d[k];
        stats_out[0] = 1; stats_out[1] = 1; stats_out[2] = 1; stats_out[3] = 0;
        stats_out[4] = (uint64_t)((now_ms() - t0) * 1000.0);
        stats_out[5] = 1;
        pthread_mutex_destroy(&sh->res_mtx);
        free(sh);
        return 1;
    }

    /* 2) Kademeli (r_tail, chi^2 zarf) 8-çekirdek taraması: 16 -> 20 -> 24 -> 28 -> 32 -> 36 -> 40 -> r_tail */
    int r_sched[10];
    int n_r = 0;
    const int base_rs[7] = {16, 20, 24, 28, 32, 36, 40};
    for (int i = 0; i < 7; i++) {
        if (base_rs[i] < r_tail && base_rs[i] <= D) r_sched[n_r++] = base_rs[i];
    }
    r_sched[n_r++] = r_tail;

    /* (R2_mult, chi2_alpha, chi2_c0, R2_full_mult, budget_div) */
    const double stages[4][5] = {
        {1.05, 2.20, 2.0, 1.35, 8.0},
        {1.22, 2.60, 2.5, 1.44, 4.0},
        {1.38, 3.00, 3.0, 1.52, 2.0},
        {1.56, 3.45, 3.5, 1.62, 1.0}
    };

    PrefixTask *buf_a = (PrefixTask *)malloc(MAX_PREFIX_TASKS * sizeof(PrefixTask));
    PrefixTask *buf_b = (PrefixTask *)malloc(MAX_PREFIX_TASKS * sizeof(PrefixTask));
    WorkerState *workers = (WorkerState *)calloc((size_t)n_threads, sizeof(WorkerState));
    pthread_t *threads = (pthread_t *)calloc((size_t)n_threads, sizeof(pthread_t));

    uint64_t tot_nodes = 0, tot_leaves = 0, tot_ec = 0, last_tasks = 0;
    int hit_round = 0;

    for (int ri = 0; ri < n_r && !atomic_load_explicit(&sh->found, memory_order_relaxed); ri++) {
        int cur_r = r_sched[ri];
        int s = D - cur_r;
        sh->r_tail = cur_r;
        sh->s = s;

        /* L1-önbellek yerel R_tail ve y_tail kopyası */
        for (int i = 0; i < cur_r; i++) {
            sh->y_tail[i] = sh->y_res[s + i];
            const double *Rrow = R_flat + (s + i) * D + s;
            for (int k = 0; k < cur_r; k++) {
                sh->R_tail[i][k] = Rrow[k];
            }
        }

        int n_st = (cur_r <= 24) ? 3 : 4;
        for (int st = 0; st < n_st && !atomic_load_explicit(&sh->found, memory_order_relaxed); st++) {
            double r2_tail = stages[st][0] * (double)cur_r;
            double alpha   = stages[st][1];
            double c0      = stages[st][2];
            sh->R2_full = stages[st][3] * (double)D;
            for (int depth = 0; depth < cur_r; depth++) {
                double k1 = (double)(depth + 1);
                double env = k1 + alpha * sqrt(2.0 * k1) + c0;
                sh->bound[depth] = (env < r2_tail) ? env : r2_tail;
            }

            uint64_t bud = (uint64_t)((double)max_nodes_per_round / stages[st][4]);
            if (cur_r <= 24 && bud > 3000000ULL) bud = 3000000ULL;
            if (cur_r == 28 && bud > 12000000ULL) bud = 12000000ULL;
            if (bud < 150000ULL) bud = 150000ULL;
            sh->max_nodes = bud;

            atomic_store_explicit(&sh->shared_nodes, 0, memory_order_relaxed);
            atomic_store_explicit(&sh->shared_leaves, 0, memory_order_relaxed);
            atomic_store_explicit(&sh->shared_ec, 0, memory_order_relaxed);
            atomic_store_explicit(&sh->next_task, 0, memory_order_relaxed);

            int target_t = (n_threads > 1) ? (n_threads * 64) : 16;
            size_t nt = build_prefix_tasks(sh, target_t, buf_a, buf_b);
            last_tasks = (uint64_t)nt;
            if (nt == 0) continue;

            int active_th = n_threads;
            if ((size_t)active_th > nt) active_th = (int)nt;

            if (active_th == 1) {
                memset(&workers[0], 0, sizeof(WorkerState));
                workers[0].shared = sh;
                workers[0].tid = 0;
                worker_thread_main(&workers[0]);
            } else {
                for (int t = 0; t < active_th; t++) {
                    memset(&workers[t], 0, sizeof(WorkerState));
                    workers[t].shared = sh;
                    workers[t].tid = t;
                    pthread_create(&threads[t], NULL, worker_thread_main, &workers[t]);
                }
                for (int t = 0; t < active_th; t++) {
                    pthread_join(threads[t], NULL);
                }
            }

            tot_nodes += atomic_load_explicit(&sh->shared_nodes, memory_order_relaxed);
            tot_leaves += atomic_load_explicit(&sh->shared_leaves, memory_order_relaxed);
            tot_ec += atomic_load_explicit(&sh->shared_ec, memory_order_relaxed);

            if (atomic_load_explicit(&sh->found, memory_order_acquire)) {
                hit_round = cur_r * 10 + (st + 1);
                break;
            }
        }
    }

    int ok = atomic_load_explicit(&sh->found, memory_order_acquire);
    if (ok) {
        for (int k = 0; k < 4; k++) d_out_limbs[k] = sh->d_found.d[k];
    }
    stats_out[0] = tot_nodes;
    stats_out[1] = tot_leaves;
    stats_out[2] = tot_ec;
    stats_out[3] = (uint64_t)hit_round;
    stats_out[4] = (uint64_t)((now_ms() - t0) * 1000.0);
    stats_out[5] = last_tasks;

    free(threads);
    free(workers);
    free(buf_b);
    free(buf_a);
    pthread_mutex_destroy(&sh->res_mtx);
    free(sh);
    return ok;
}

/* Geriye dönük uyumlu sarmalayıcı (varsayılan 8 çekirdek) */
int bdd_predicate_enum_solve(
    int D,
    const double *R_flat,
    const double *y_vec,
    const uint64_t *dd_limbs,
    const uint64_t *half_n_limbs,
    const uint64_t *pm_x_limbs,
    const uint64_t *pm_y_limbs,
    int r_tail,
    uint64_t max_nodes_per_round,
    uint64_t *d_out_limbs,
    uint64_t *stats_out
) {
    uint64_t ext[6] = {0};
    int ok = bdd_predicate_enum_solve_mt(
        D, R_flat, y_vec, dd_limbs, half_n_limbs, pm_x_limbs, pm_y_limbs,
        r_tail, max_nodes_per_round, 8, d_out_limbs, ext
    );
    for (int i = 0; i < 5; i++) stats_out[i] = ext[i];
    return ok;
}
