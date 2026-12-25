#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "r43_deletion.inc"

static uint32_t split32(uint64_t *s) {
    uint64_t z = (*s += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return (uint32_t)(z ^ (z >> 31));
}

int main(void) {
    uint64_t rng = UINT64_C(0x50F75A4320261224);
    uint64_t digest = UINT64_C(14695981039346656037);
    for (int trial = 0; trial < 4096; trial++) {
        r43_deletion w, w0;
        memset(&w, 0, sizeof(w));
        uint32_t d = (trial == 0) ? 0x0007f03fu : split32(&rng);
        w.w12[0]  = split32(&rng);
        w.w11a[0] = split32(&rng);
        w.w11b[0] = w.w11a[0];                    /* dW[11] = 0 forced by dW[12]=dW[27]=0 */
        w.w10b[0] = split32(&rng);
        w.w10a[0] = (uint32_t)(w.w10b[0] - d);    /* dW[10] = -delta forced by dW[26]=0   */
        w.w19b[0] = split32(&rng);
        w.w19a[0] = (uint32_t)(w.w19b[0] + d);    /* dW[19] = +delta                      */
        w.w20[0]  = split32(&rng);
        w.w24[0]  = split32(&rng);
        w.w25[0]  = split32(&rng);
        memcpy(&w0, &w, sizeof(w));

        r43_coupled_delete(&w);
        if (w.w27a[0] != w.w27b[0] || w.w26a[0] != w.w26b[0] ||
            w.dw11[0] != 0u || w.dw10[0] != (uint32_t)(0u - d) ||
            w.delta[0] != d) {
            fprintf(stderr, "FAIL forward at trial %d\n", trial);
            return 1;
        }
        digest = (digest ^ (uint64_t)w.w27a[0] ^ ((uint64_t)w.w26a[0] << 32)) * UINT64_C(1099511628211);
        r43_coupled_delete_back(&w);
        if (memcmp(&w, &w0, sizeof(w)) != 0) {
            fprintf(stderr, "FAIL rewind at trial %d\n", trial);
            return 2;
        }
    }
    /* Negative control: perturb w11b by 1 bit -> breaks quiet W[27] */
    {
        r43_deletion nc;
        memset(&nc, 0, sizeof(nc));
        nc.w11b[0] = 1u;
        r43_coupled_delete(&nc);
        if (nc.dw11[0] == 0u) {
            fprintf(stderr, "FAIL NC\n");
            return 3;
        }
        r43_coupled_delete_back(&nc);
    }
    printf("R43_GLEAN_PASS trials=4096 bytes=%zu digest=%016llx\n",
           sizeof(r43_deletion), (unsigned long long)digest);
    return 0;
}
