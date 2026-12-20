#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <omp.h>

typedef unsigned __int128 u128;

typedef struct {
    uint64_t r;
    uint64_t coeff;   /* 3^q */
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

    /* Keep coeff_u * 3 <= 2^64 - 1 so coeff_u fits cleanly in uint64_t */
    while (rem_pow > 0 && coeff_u <= (UINT64_MAX / 3)) {
        coeff_u *= 3;
        val = 3 * val + 1;

        while (rem_pow > 0 && ((val & 1) == 0)) {
            val >>= 1;
            rem_pow--;
            total_shift++;
        }

        /* Only check slope < 2^K if coeff_u << rem_pow cannot overflow u128 */
        if (rem_pow < 64) {
            u128 slope = coeff_u << rem_pow;
            if (slope < MOD && val <= (u128)r) {
                return 1;
            }
        }
    }

    if (out != NULL) {
        /* Reconstruct exact C_q = (val << total_shift) - coeff_u * r */
        u128 lhs = val << total_shift;
        u128 c_q = lhs - coeff_u * (u128)r;

        out->r = r;
        out->coeff = (uint64_t)coeff_u;
        out->add_hi = (uint64_t)(c_q >> 64);
        out->add_lo = (uint64_t)c_q;
        out->shift = total_shift;
    }
    return 0;
}

typedef struct {
    Cylinder *buf;
    uint64_t cnt;
    uint64_t cap;
} SurvVec;

static void vec_push(SurvVec *v, Cylinder c) {
    if (v->cnt == v->cap) {
        v->cap = (v->cap == 0) ? 65536 : v->cap * 2;
        Cylinder *nb = (Cylinder *)realloc(v->buf, v->cap * sizeof(Cylinder));
        if (!nb) {
            fprintf(stderr, "Out of memory allocating survivor buffer\n");
            exit(1);
        }
        v->buf = nb;
    }
    v->buf[v->cnt++] = c;
}

/* Top-down DFS pruning from k = 19 to target_k = 52 */
static void expand_sieve_dfs(uint64_t r, uint32_t k, uint32_t target_k, SurvVec *out) {
    Cylinder c;
    if (analyze_cylinder_modK(r, k, (k == target_k) ? &c : NULL)) {
        return; /* Pruned: all extensions mod 2^52 descend */
    }
    if (k == target_k) {
        vec_push(out, c);
        return;
    }
    expand_sieve_dfs(r, k + 1, target_k, out);
    expand_sieve_dfs(r | (1ULL << k), k + 1, target_k, out);
}

static inline int check_trajectory_fast(u128 x0, const Cylinder *cyl, uint32_t max_steps) {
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
    const char *cache_path = "certificates/strip_71_72_mod44/sieve_mod52.bin";

    double ts = omp_get_wtime();
    uint64_t num_surv = 0;
    Cylinder *surv = NULL;

    FILE *fcache = fopen(cache_path, "rb");
    if (fcache != NULL) {
        if (fread(&num_surv, sizeof(uint64_t), 1, fcache) == 1 && num_surv > 0) {
            surv = (Cylinder *)malloc(num_surv * sizeof(Cylinder));
            if (!surv || fread(surv, sizeof(Cylinder), num_surv, fcache) != num_surv) {
                free(surv);
                surv = NULL;
                num_surv = 0;
            }
        }
        fclose(fcache);
    }

    if (surv == NULL) {
        /* Expand 3 mod-2^19 roots to 3 * 2^12 = 12,288 mod-2^31 tasks for parallel DFS */
        const uint32_t SPLIT_K = 31;
        const uint64_t split_count = 1ULL << (SPLIT_K - K19); /* 4096 per root */
        const uint64_t total_tasks = 3 * split_count;

        int max_threads = omp_get_max_threads();
        SurvVec *tvecs = (SurvVec *)calloc(max_threads, sizeof(SurvVec));

        #pragma omp parallel for schedule(dynamic, 1)
        for (uint64_t idx = 0; idx < total_tasks; idx++) {
            int tid = omp_get_thread_num();
            int cls = (int)(idx / split_count);
            uint64_t hi = idx % split_count;
            uint64_t r31 = (hi << K19) | mod19_survivors[cls];
            expand_sieve_dfs(r31, SPLIT_K, K52, &tvecs[tid]);
        }

        for (int t = 0; t < max_threads; t++) num_surv += tvecs[t].cnt;
        surv = (Cylinder *)malloc(num_surv * sizeof(Cylinder));
        uint64_t pos = 0;
        for (int t = 0; t < max_threads; t++) {
            for (uint64_t k = 0; k < tvecs[t].cnt; k++) {
                surv[pos++] = tvecs[t].buf[k];
            }
            free(tvecs[t].buf);
        }
        free(tvecs);

        FILE *fout = fopen(cache_path, "wb");
        if (fout != NULL) {
            fwrite(&num_surv, sizeof(uint64_t), 1, fout);
            fwrite(surv, sizeof(Cylinder), num_surv, fout);
            fclose(fout);
        }
    }

    double sieve_time = omp_get_wtime() - ts;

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
