#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <omp.h>

typedef unsigned __int128 u128;

typedef struct {
    uint64_t r;
    uint64_t coeff;   /* 3^q (fits in 64 bits for q <= 40) */
    uint64_t add_hi;  /* high 64 bits of C_q */
    uint64_t add_lo;  /* low 64 bits of C_q */
    uint32_t shift;   /* total 2-adic divisions P_q */
} Cylinder;

static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo != 0) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

/* Returns 1 if unconditionally descends for all upper bits;
   otherwise returns 0 and fills the exact affine jump (3^q * x + C_q) >> P_q */
static int analyze_cylinder_modK(uint64_t r, uint32_t K, Cylinder *out) {
    uint32_t rem_pow = K;
    uint32_t total_shift = 0;
    u128 coeff_u = 1;
    u128 val = r;
    const u128 MOD = ((u128)1 << K);

    while (rem_pow > 0 && coeff_u < (1ULL << 61)) {
        coeff_u *= 3;
        val = 3 * val + 1;

        while (rem_pow > 0 && ((val & 1) == 0)) {
            val >>= 1;
            rem_pow--;
            total_shift++;
        }

        u128 slope = coeff_u << rem_pow;
        if (slope < MOD && val <= (u128)r) {
            return 1;
        }
    }

    /* Reconstruct exact C_q from val = (coeff_u * r + C_q) >> total_shift */
    u128 lhs = val << total_shift;
    u128 c_q = lhs - coeff_u * (u128)r;

    out->r = r;
    out->coeff = (uint64_t)coeff_u;
    out->add_hi = (uint64_t)(c_q >> 64);
    out->add_lo = (uint64_t)c_q;
    out->shift = total_shift;
    return 0;
}

static inline int check_trajectory_fast(u128 x0, const Cylinder *cyl, uint32_t max_steps) {
    /* Step 0: Instant jump over all K=52 pre-sieved bits in ONE operation */
    u128 c_q = (((u128)cyl->add_hi) << 64) | (u128)cyl->add_lo;
    u128 x = ((u128)cyl->coeff * x0 + c_q) >> cyl->shift;
    if (x < x0) return 1;

    const u128 overflow_limit = ((u128)1 << 126);
    for (uint32_t step = 0; step < max_steps; step++) {
        while ((x & 15) == 5 && x > 5) {
            x >>= 4;
        }
        if (x < x0) return 1;
        if (x > overflow_limit) return 0;

        u128 y = 3 * x + 1;
        int p = ctz128(y);
        x = y >> p;
        if (x < x0) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    const uint64_t mod19_survivors[3] = {258207ULL, 520351ULL, 231583ULL};
    const uint32_t K19 = 19;
    const uint32_t K52 = 52;
    const uint64_t expansions = 1ULL << (K52 - K19); /* 2^33 */
    const char *cache_path = "certificates/strip_71_72_mod44/sieve_mod52.bin";

    double ts = omp_get_wtime();
    uint64_t num_surv = 0;
    Cylinder *surv = NULL;

    FILE *fcache = fopen(cache_path, "rb");
    if (fcache != NULL) {
        if (fread(&num_surv, sizeof(uint64_t), 1, fcache) == 1 && num_surv > 0) {
            surv = (Cylinder *)malloc(num_surv * sizeof(Cylinder));
            if (fread(surv, sizeof(Cylinder), num_surv, fcache) != num_surv) {
                free(surv);
                surv = NULL;
                num_surv = 0;
            }
        }
        fclose(fcache);
    }

    if (surv == NULL) {
        int max_threads = omp_get_max_threads();
        Cylinder **thread_bufs = (Cylinder **)malloc(max_threads * sizeof(Cylinder *));
        uint64_t *thread_counts = (uint64_t *)calloc(max_threads, sizeof(uint64_t));

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            uint64_t cap = 65536;
            uint64_t cnt = 0;
            Cylinder *buf = (Cylinder *)malloc(cap * sizeof(Cylinder));

            #pragma omp for schedule(dynamic, 4096)
            for (uint64_t idx = 0; idx < 3 * expansions; idx++) {
                int cls = (int)(idx / expansions);
                uint64_t hi = idx % expansions;
                uint64_t r52 = (hi << K19) | mod19_survivors[cls];

                Cylinder c;
                if (!analyze_cylinder_modK(r52, K52, &c)) {
                    if (cnt == cap) {
                        cap *= 2;
                        buf = (Cylinder *)realloc(buf, cap * sizeof(Cylinder));
                    }
                    buf[cnt++] = c;
                }
            }
            thread_bufs[tid] = buf;
            thread_counts[tid] = cnt;
        }

        for (int t = 0; t < max_threads; t++) num_surv += thread_counts[t];
        surv = (Cylinder *)malloc(num_surv * sizeof(Cylinder));
        uint64_t pos = 0;
        for (int t = 0; t < max_threads; t++) {
            for (uint64_t k = 0; k < thread_counts[t]; k++) {
                surv[pos++] = thread_bufs[t][k];
            }
            free(thread_bufs[t]);
        }
        free(thread_bufs);
        free(thread_counts);

        FILE *fout = fopen(cache_path, "wb");
        if (fout != NULL) {
            fwrite(&num_surv, sizeof(uint64_t), 1, fout);
            fwrite(surv, sizeof(Cylinder), num_surv, fout);
            fclose(fout);
        }
    }

    double sieve_time = omp_get_wtime() - ts;

    /* At K=52, [2^71, 2^72) has 2^(71-52) = 2^19 = 524,288 total upper blocks!
       Map caller's 2^27 block coordinates cleanly down to 2^19 blocks (shift by 8). */
    const uint64_t u_start = (1ULL << 19);
    const uint64_t total_u_blocks = (1ULL << 19);

    uint64_t raw_count = (argc > 1) ? strtoull(argv[1], NULL, 10) : 524288ULL;
    uint64_t raw_offset = (argc > 2) ? strtoull(argv[2], NULL, 10) : 0ULL;
    uint64_t u_count = raw_count >> 8;
    uint64_t u_offset = raw_offset >> 8;
    if (u_count == 0) u_count = 1;
    if (u_offset + u_count > total_u_blocks) u_count = total_u_blocks - u_offset;

    double t0 = omp_get_wtime();
    uint64_t failures = 0;

    #pragma omp parallel for reduction(+:failures) schedule(dynamic, 16)
    for (uint64_t b = 0; b < u_count; b++) {
        u128 base_u = ((u128)(u_start + u_offset + b)) << K52;
        for (uint64_t j = 0; j < num_surv; j++) {
            u128 x0 = base_u | (u128)surv[j].r;
            if (!check_trajectory_fast(x0, &surv[j], 2500)) {
                #pragma omp critical
                {
                    fprintf(stderr, "ALERT: Unverified candidate at block %llu, r52=%llu\n",
                            (unsigned long long)(u_offset + b), (unsigned long long)surv[j].r);
                }
                failures++;
            }
        }
    }

    double elapsed = omp_get_wtime() - t0;
    printf("{\"sieve_sec\": %.3f, \"num_surv44\": %llu, \"u_offset\": %llu, \"u_count\": %llu, \"active_checks\": %llu, \"verify_sec\": %.3f, \"failures\": %llu}\n",
           sieve_time,
           (unsigned long long)num_surv,
           (unsigned long long)u_offset,
           (unsigned long long)u_count,
           (unsigned long long)(u_count * num_surv),
           elapsed,
           (unsigned long long)failures);

    free(surv);
    return (failures == 0) ? 0 : 1;
}
