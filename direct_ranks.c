/* Direct full-size binary rank certificates, independent of the small
   Python kernel/quotient checks. C11. Peak storage about 530 MiB.
   cc -std=c11 -O3 -march=native direct_ranks.c -o direct_ranks
   ./direct_ranks
*/
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t word;

static void *storage(size_t elements, size_t bytes) {
    void *p = calloc(elements, bytes);
    if (!p) { perror("allocation"); exit(2); }
    return p;
}

/* SplitMix64, initialized anew for each test. */
static word next_word(word *state) {
    word z = (*state += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z>>30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z>>27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z>>31);
}

static int ipow(int a, int b) {
    int x=1;
    for (int i=0; i<b; ++i) x *= a;
    return x;
}

/* Digit for min(i,j), max(i,j) in colex order, skipping 00 for C. */
static int box_index(int x, int y, int d, int N, int centered) {
    int index=0;
    int radix=d*(d+1)/2-centered;
    for (int k=0; k<N; ++k) {
        int i=x%d, j=y%d;
        int lo=i<j ? i:j, hi=i<j ? j:i;
        int digit=hi*(hi+1)/2+lo-centered;
        if (digit<0) return -1;
        index = index*radix+digit;
        x/=d; y/=d;
    }
    return index;
}

/* Row-reduce blocks of at most 32 consecutive columns. The pivot rows
   are reduced on their pivot columns. Four small lookup tables store
   combinations of groups of at most eight pivot rows. */
static int rank_mod_two(word **a, int rows, int cols, int stride) {
    word *tab=storage(4*256*(size_t)stride, sizeof(word));
    int rank=0;
    for (int col=0; col<cols && rank<rows; col+=32) {
        int off=col/64, shift=col%64;
        int top=rank;
        for (int bit=0; bit<32 && col+bit<cols && rank<rows; ++bit) {
            word mask=UINT64_C(1)<<(shift+bit);
            int pick=rank;
            while (pick<rows) {
                word *r=a[pick];
                /* Only the entries in the current panel determine a pivot.
                   Reduce this candidate by the previously chosen rows. */
                for (int j=top; j<rank; ++j) {
                    uint32_t pat=(uint32_t)(a[j][off]>>shift);
                    uint32_t pivot=pat & (0u-pat);
                    if (((uint32_t)(r[off]>>shift)) & pivot) {
                        for (int z=off; z<stride; ++z) r[z]^=a[j][z];
                    }
                }
                if (r[off]&mask) break;
                ++pick;
            }
            if (pick==rows) continue;
            word *r=a[pick]; a[pick]=a[rank]; a[rank]=r;
            for (int j=top; j<rank; ++j) if (a[j][off]&mask) {
                for (int z=off; z<stride; ++z) a[j][z]^=r[z];
            }
            ++rank;
        }
        if (rank==top) continue;
        word *tables[4];
        for (int g=0; g<4; ++g) {
            word *base=tables[g]=tab+(size_t)g*256*stride;
            memset(base+off, 0, (stride-off)*sizeof(word));
            word *bybit[8]={NULL};
            for (int j=top; j<rank; ++j) {
                uint32_t pat=(uint32_t)(a[j][off]>>shift);
                int b=0;
                while (((pat>>b)&1u)==0u) ++b;
                if (b/8==g) bybit[b%8]=a[j];
            }
            for (int b=0; b<8; ++b) {
                int span=1<<b;
                word *add=bybit[b] ? bybit[b] : base;
                for (int i=0; i<span; ++i) {
                    word *u=base+(size_t)i*stride;
                    word *v=u+(size_t)span*stride;
                    for (int z=off; z<stride; ++z) v[z]=u[z]^add[z];
                }
            }
        }
        for (int j=rank; j<rows; ++j) {
            word *r=a[j];
            uint32_t mask=(uint32_t)(r[off]>>shift);
            if (!mask) continue;
            word *w0=tables[0]+(size_t)(mask&255)*stride;
            word *w1=tables[1]+(size_t)((mask>>8)&255)*stride;
            word *w2=tables[2]+(size_t)((mask>>16)&255)*stride;
            word *w3=tables[3]+(size_t)(mask>>24)*stride;
            for (int z=off; z<stride; ++z) r[z]^=w0[z]^w1[z]^w2[z]^w3[z];
            if ((uint32_t)(r[off]>>shift)) {
                fprintf(stderr,"Panel reduction failed.\n"); exit(3);
            }
        }
    }
    free(tab);
    return rank;
}

static int certify(int d, int N, int centered, int m) {
    int n=ipow(d,N), R=ipow(d*(d+1)/2-centered,N);
    int rows=n*n, cols=m*R;
    if ((m-1)*R>=rows || cols<rows) return 0;
    int stride=(cols+63)/64;
    word *data=storage((size_t)rows*stride,sizeof(word));
    word **a=storage(rows,sizeof(*a));
    for (int j=0; j<rows; ++j) a[j]=data+(size_t)j*stride;
    word state=UINT64_C(1);
    for (int j=0; j<m; ++j)
        for (int i=0; i<n; ++i)
            for (int x=0; x<n; ++x) {
                if (!(next_word(&state)&1)) continue;
                for (int y=0; y<n; ++y) {
                    int index=box_index(x,y,d,N,centered);
                    if (index<0) continue;
                    int col=j*R+index;
                    a[i*n+y][col/64]^=UINT64_C(1)<<(col%64);
                }
            }
    int rank=rank_mod_two(a,rows,cols,stride);
    printf("%c d=%d N=%d m=%d  %d x %d  rank=%d\n",
           centered?'C':'I',d,N,m,rows,cols,rank);
    fflush(stdout);
    free(data);
    free(a);
    return rank==rows;
}

int main(void) {
    int ok=certify(6,2,0,3);
    ok &= certify(3,3,1,6);
    ok &= certify(3,5,1,19);
    ok &= certify(4,4,1,10);
    return ok?0:1;
}
