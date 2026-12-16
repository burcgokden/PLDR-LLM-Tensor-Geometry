/* Exact row Gram used for Appendix D.5. The caller checks d <= 4096
   and absolute entries below 2^25, bounding each partial sum by 2^62. */
#include <stdint.h>

void gram(int n, int d, const int32_t *X, int64_t *G) {
    #pragma omp parallel for schedule(dynamic, 4)
    for (int i = 0; i < n; i++) {
        const int32_t *a = X + i*d;
        for (int j = 0; j <= i; j++) {
            const int32_t *b = X + j*d;
            int64_t s = 0;
            #pragma omp simd reduction(+:s)
            for (int k = 0; k < d; k++)
                s += (int64_t)a[k] * b[k];
            G[i*n+j] = G[j*n+i] = s;
        }
    }
}
