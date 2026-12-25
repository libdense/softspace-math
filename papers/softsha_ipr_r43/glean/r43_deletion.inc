#ifndef GLEAN_SAID_BASE
#define GLEAN_SAID_BASE
#ifndef GLEAN_SAID
#define GLEAN_SAID
#endif
#include <stddef.h>
#include <stdint.h>
#ifdef __CUDACC__
#define GLEAN_HD __host__ __device__
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 6)
#else
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 4)
#endif
#define GLEAN_STAGE_BARRIER() __syncthreads()
#else
#define GLEAN_HD
#define GLEAN_CUDA_LAUNCH_BOUNDS
#define GLEAN_STAGE_BARRIER() ((void)0)
#endif
#ifdef __cplusplus
#ifndef __auto_type
#define __auto_type auto
#endif
#endif
/* with GLEAN_TRUE every number the theorem asks for is looked at, and at the end it says how many were not so */
#ifdef GLEAN_TRUE
#include <stdio.h>
#include <string.h>
#ifdef __CUDACC__
__managed__ static unsigned long long glean_asked, glean_wrong;
#ifdef __CUDA_ARCH__
#define glean_true(c) ((void)(atomicAdd(&glean_asked, 1ULL), atomicAdd(&glean_wrong, (unsigned long long)(!(c)))))
#else
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
#else
static int64_t glean_asked, glean_wrong;
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
static __attribute__((destructor)) void glean_says(void) { fprintf(stderr, "%lld numbers were asked for and %lld of them were wrong\n", (long long)glean_asked, (long long)glean_wrong); }
static inline __attribute__((unused)) uint64_t glean_sum(const void *p, size_t n) {
    const unsigned char *b = (const unsigned char *)p;
    uint64_t h0 = UINT64_C(1469598103934665603), h1 = UINT64_C(1469598103934665603) ^ UINT64_C(0x9e3779b97f4a7c15);
    uint64_t h2 = UINT64_C(1469598103934665603) ^ UINT64_C(0xbf58476d1ce4e5b9), h3 = UINT64_C(1469598103934665603) ^ UINT64_C(0x94d049bb133111eb);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, b + i, 8); memcpy(&w1, b + i + 8, 8); memcpy(&w2, b + i + 16, 8); memcpy(&w3, b + i + 24, 8);
        h0 = (h0 ^ w0) * UINT64_C(1099511628211); h1 = (h1 ^ w1) * UINT64_C(1099511628211);
        h2 = (h2 ^ w2) * UINT64_C(1099511628211); h3 = (h3 ^ w3) * UINT64_C(1099511628211);
    }
    uint64_t h = (h0 ^ (h1 * UINT64_C(0x9e3779b97f4a7c15))) ^ (h2 * UINT64_C(0xbf58476d1ce4e5b9)) ^ (h3 * UINT64_C(0x94d049bb133111eb));
    for (; i < n; i++) h = (h ^ b[i]) * UINT64_C(1099511628211);
    return h;
}
#else
#define glean_true(c) ((void)0)
#endif
/* v + e in the m numbers from lo on, for a v that is one of them */
static inline __attribute__((unused)) GLEAN_HD int32_t glean_round(int32_t v, int64_t e, int32_t lo, int32_t m) {
    int64_t s = (int64_t)v + (e % (int64_t)m);
    s -= (int64_t)m & -(int64_t)(s >= (int64_t)lo + (int64_t)m);
    s += (int64_t)m & -(int64_t)(s < (int64_t)lo);
    return (int32_t)s;
}
#define GLEAN_SWAP(T, a, b) do { const T s_ = (a); (a) = (b); (b) = s_; } while (0)
#endif
static inline __attribute__((unused)) GLEAN_HD int64_t r32(int64_t x, int64_t n) { return (((x & INT64_C(4294967295)) >> n) | (((x & INT64_C(4294967295)) << (32 - n)) & INT64_C(4294967295))) & INT64_C(4294967295); }
static inline __attribute__((unused)) GLEAN_HD int64_t s0(int64_t x) { return (r32(x, 7) ^ r32(x, 18)) ^ ((x & INT64_C(4294967295)) >> 3); }
static inline __attribute__((unused)) GLEAN_HD int64_t s1(int64_t x) { return (r32(x, 17) ^ r32(x, 19)) ^ ((x & INT64_C(4294967295)) >> 10); }
static inline __attribute__((unused)) GLEAN_HD int64_t sched(int64_t m16, int64_t m15, int64_t m7, int64_t m2) { return (((s1(m2) + m7) + s0(m15)) + m16) & INT64_C(4294967295); }
typedef struct r43_deletion {
    uint32_t w12[1];
    uint32_t w11a[1];
    uint32_t w11b[1];
    uint32_t w10a[1];
    uint32_t w10b[1];
    uint32_t w19a[1];
    uint32_t w19b[1];
    uint32_t w20[1];
    uint32_t w24[1];
    uint32_t w25[1];
    uint32_t w26a[1];
    uint32_t w26b[1];
    uint32_t w27a[1];
    uint32_t w27b[1];
    uint32_t dw11[1];
    uint32_t dw10[1];
    uint32_t delta[1];
} r43_deletion;
_Static_assert(sizeof(r43_deletion) == sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1) + sizeof(uint32_t) * (1), "every byte is a register's");
static void r43_coupled_delete(r43_deletion *w) {
    w->w27a[0] = (uint32_t)((uint32_t)w->w27a[0] + (uint32_t)(sched(w->w11a[0], w->w12[0], w->w20[0], w->w25[0])));
    w->w27b[0] = (uint32_t)((uint32_t)w->w27b[0] + (uint32_t)(sched(w->w11b[0], w->w12[0], w->w20[0], w->w25[0])));
    w->w26a[0] = (uint32_t)((uint32_t)w->w26a[0] + (uint32_t)(sched(w->w10a[0], w->w11a[0], w->w19a[0], w->w24[0])));
    w->w26b[0] = (uint32_t)((uint32_t)w->w26b[0] + (uint32_t)(sched(w->w10b[0], w->w11b[0], w->w19b[0], w->w24[0])));
    {
        uint32_t t_0 = 0;
        uint32_t t_1 = 0;
        uint32_t t_2 = 0;
        t_0 = (uint32_t)((uint32_t)t_0 + (uint32_t)((w->w27a[0] - w->w27b[0])));
        t_1 = (uint32_t)((uint32_t)t_1 + (uint32_t)(((w->w26a[0] - w->w26b[0]) - (w->w19a[0] - w->w19b[0]))));
        t_2 = (uint32_t)((uint32_t)t_2 + (uint32_t)((w->w19a[0] - w->w19b[0])));
        w->dw11[0] = (uint32_t)((uint32_t)w->dw11[0] + (uint32_t)(t_0));
        w->dw10[0] = (uint32_t)((uint32_t)w->dw10[0] + (uint32_t)(t_1));
        w->delta[0] = (uint32_t)((uint32_t)w->delta[0] + (uint32_t)(t_2));
        t_2 = (uint32_t)((uint32_t)t_2 - (uint32_t)((w->w19a[0] - w->w19b[0])));
        t_1 = (uint32_t)((uint32_t)t_1 - (uint32_t)(((w->w26a[0] - w->w26b[0]) - (w->w19a[0] - w->w19b[0]))));
        t_0 = (uint32_t)((uint32_t)t_0 - (uint32_t)((w->w27a[0] - w->w27b[0])));
    }
}
static void r43_coupled_delete_back(r43_deletion *w) {
    {
        uint32_t t_0 = 0;
        uint32_t t_1 = 0;
        uint32_t t_2 = 0;
        t_0 = (uint32_t)((uint32_t)t_0 + (uint32_t)((w->w27a[0] - w->w27b[0])));
        t_1 = (uint32_t)((uint32_t)t_1 + (uint32_t)(((w->w26a[0] - w->w26b[0]) - (w->w19a[0] - w->w19b[0]))));
        t_2 = (uint32_t)((uint32_t)t_2 + (uint32_t)((w->w19a[0] - w->w19b[0])));
        w->delta[0] = (uint32_t)((uint32_t)w->delta[0] - (uint32_t)(t_2));
        w->dw10[0] = (uint32_t)((uint32_t)w->dw10[0] - (uint32_t)(t_1));
        w->dw11[0] = (uint32_t)((uint32_t)w->dw11[0] - (uint32_t)(t_0));
        t_2 = (uint32_t)((uint32_t)t_2 - (uint32_t)((w->w19a[0] - w->w19b[0])));
        t_1 = (uint32_t)((uint32_t)t_1 - (uint32_t)(((w->w26a[0] - w->w26b[0]) - (w->w19a[0] - w->w19b[0]))));
        t_0 = (uint32_t)((uint32_t)t_0 - (uint32_t)((w->w27a[0] - w->w27b[0])));
    }
    w->w26b[0] = (uint32_t)((uint32_t)w->w26b[0] - (uint32_t)(sched(w->w10b[0], w->w11b[0], w->w19b[0], w->w24[0])));
    w->w26a[0] = (uint32_t)((uint32_t)w->w26a[0] - (uint32_t)(sched(w->w10a[0], w->w11a[0], w->w19a[0], w->w24[0])));
    w->w27b[0] = (uint32_t)((uint32_t)w->w27b[0] - (uint32_t)(sched(w->w11b[0], w->w12[0], w->w20[0], w->w25[0])));
    w->w27a[0] = (uint32_t)((uint32_t)w->w27a[0] - (uint32_t)(sched(w->w11a[0], w->w12[0], w->w20[0], w->w25[0])));
}
