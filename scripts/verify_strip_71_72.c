#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <omp.h>

typedef unsigned __int128 u128;

static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo != 0) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

static int cylinder_descends_modK(uint64_t r, uint32_t K, uint32_t max_steps) {
    uint32_t rem_pow = K;
    u128 coeff_u = 1;
    u128 val = r;
    const u128 MOD = ((u128)1 << K);

    for (uint32_t step = 0; step < max_steps; step++) {
        if (rem_pow == 0) break;
        coeff_u *= 3;
        val = 3 * val + 1;

        while (rem_pow > 0 && ((val & 1) == 0)) {
            val >>= 1;
            rem_pow--;
        }

        u128 slope = coeff_u << rem_pow;
        if (slope < MOD && val <= (u128)r) {
            return 1;
        }
    }
    return 0;
}

static inline int check_trajectory_descent(u128 x0, uint32_t max_steps) {
    u128 x = x0;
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
    const uint32_t K44 = 44;
    const uint64_t expansions = 1ULL << (K44 - K19);

    double ts = omp_get_wtime();
    int max_threads = omp_get_max_threads();
    uint64_t **thread_bufs = (uint64_t **)malloc(max_threads * sizeof(uint64_t *));
    uint64_t *thread_counts = (uint64_t *)calloc(max_threads, sizeof(uint64_t));

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        uint64_t cap = 65536;
        uint64_t cnt = 0;
        uint64_t *buf = (uint64_t *)malloc(cap * sizeof(uint64_t));

        #pragma omp for schedule(dynamic, 1024)
        for (uint64_t idx = 0; idx < 3 * expansions; idx++) {
            int cls = (int)(idx / expansions);
            uint64_t hi = idx % expansions;
            uint64_t r44 = (hi << K19) | mod19_survivors[cls];

            if (!cylinder_descends_modK(r44, K44, 70)) {
                if (cnt == cap) {
                    cap *= 2;
                    buf = (uint64_t *)realloc(buf, cap * sizeof(uint64_t));
                }
                buf[cnt++] = r44;
            }
        }
        thread_bufs[tid] = buf;
        thread_counts[tid] = cnt;
    }

    uint64_t num_surv44 = 0;
    for (int t = 0; t < max_threads; t++) num_surv44 += thread_counts[t];

    uint64_t *surv44 = (uint64_t *)malloc(num_surv44 * sizeof(uint64_t));
    uint64_t pos = 0;
    for (int t = 0; t < max_threads; t++) {
        for (uint64_t k = 0; k < thread_counts[t]; k++) {
            surv44[pos++] = thread_bufs[t][k];
        }
        free(thread_bufs[t]);
    }
    free(thread_bufs);
    free(thread_counts);

    double sieve_time = omp_get_wtime() - ts;
    const uint64_t u_start = (1ULL << 27);
    const uint64_t total_u_blocks = (1ULL << 27);

    uint64_t u_count = (argc > 1) ? strtoull(argv[1], NULL, 10) : 524288ULL;
    uint64_t u_offset = (argc > 2) ? strtoull(argv[2], NULL, 10) : 0ULL;
    if (u_offset + u_count > total_u_blocks) u_count = total_u_blocks - u_offset;

    double t0 = omp_get_wtime();
    uint64_t failures = 0;

    #pragma omp parallel for reduction(+:failures) schedule(dynamic, 64)
    for (uint64_t b = 0; b < u_count; b++) {
        u128 base_u = ((u128)(u_start + u_offset + b)) << K44;
        for (uint64_t j = 0; j < num_surv44; j++) {
            u128 x0 = base_u | (u128)surv44[j];
            if (!check_trajectory_descent(x0, 2500)) {
                #pragma omp critical
                {
                    fprintf(stderr, "ALERT: Unverified candidate at block %llu, r44=%llu\n",
                            (unsigned long long)(u_offset + b), (unsigned long long)surv44[j]);
                }
                failures++;
            }
        }
    }

    double elapsed = omp_get_wtime() - t0;
    printf("{\"sieve_sec\": %.3f, \"num_surv44\": %llu, \"u_offset\": %llu, \"u_count\": %llu, \"active_checks\": %llu, \"verify_sec\": %.3f, \"failures\": %llu}\n",
           sieve_time,
           (unsigned long long)num_surv44,
           (unsigned long long)u_offset,
           (unsigned long long)u_count,
           (unsigned long long)(u_count * num_surv44),
           elapsed,
           (unsigned long long)failures);

    free(surv44);
    return (failures == 0) ? 0 : 1;
}
