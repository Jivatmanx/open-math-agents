/* Independent single-shortcut first-hit census. The caller supplies two
   arrays of n+1 unsigned shorts. Nonzero returns indicate a failed guard. */
#if defined(_WIN32)
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

#ifdef MIXED_NOCRT_ENTRY
int mixed_audit_attach(void *module,unsigned long reason,void *reserved) {
    (void)module; (void)reason; (void)reserved; return 1;
}
#endif

EXPORT int audit(unsigned int n, unsigned short *odds, unsigned short *clocks,
                 long long *record) {
    int maximum=0, minimum=0;
    unsigned int holder=1, minimizer=1;
    if (n<1 || n==~0u) return 1;
    odds[1]=0;
    clocks[1]=0;
    for (unsigned int seed=2; seed<=n; ++seed) {
        unsigned long long x=seed;
        unsigned int p=0, t=0;
        while (x>=seed) {
            if (x&1) {
                if (x>((~0ull)-1)/3) return 2;
                x=(3*x+1)/2;
                ++p;
            } else x/=2;
            if (++t>100000) return 3;
        }
        p+=odds[x];
        t+=clocks[x];
        if (p>65535 || t>65535) return 4;
        odds[seed]=(unsigned short)p;
        clocks[seed]=(unsigned short)t;
        if ((int)p>maximum) { maximum=(int)p; holder=seed; }
        const int delta=(int)t-2*(int)p;
        if (delta<minimum) { minimum=delta; minimizer=seed; }
    }
    record[0]=maximum; record[1]=holder; record[2]=minimum; record[3]=minimizer;
    return 0;
}

#ifdef STANDALONE
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char **argv) {
    if (argc!=2) return 1;
    unsigned long parsed=strtoul(argv[1],0,10);
    if (!parsed || parsed>=~0u) return 1;
    unsigned int n=(unsigned int)parsed;
    unsigned short *odds=calloc((size_t)n+1,sizeof(*odds));
    unsigned short *clocks=calloc((size_t)n+1,sizeof(*clocks));
    long long r[4];
    if (!odds || !clocks) return 5;
    int code=audit(n,odds,clocks,r);
    if (!code) printf("%lld %lld %lld %lld\n",r[0],r[1],r[2],r[3]);
    free(odds);free(clocks);return code;
}
#endif
