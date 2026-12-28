/* C11. A third reconstruction of the 180-bit list. The modulus here
   is 2^180-1, without the 5 low bits. Advance by a factor 9. The host
   checks endpoints and filters the necessary hits at the full modulus. */
#include <stdint.h>
#include <stddef.h>
#if defined(_WIN32)
# define EXPORT __declspec(dllexport)
#else
# define EXPORT
#endif
#define MASK ((UINT64_C(1)<<60)-1)
#define LANES 32
#ifdef __AVX512VPOPCNTDQ__
# include <immintrin.h>
#endif

typedef uint64_t word;
static inline unsigned bits(word a) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_popcountll(a);
#else
    a -= (a>>1)&UINT64_C(0x5555555555555555);
    a = (a&UINT64_C(0x3333333333333333))+((a>>2)&UINT64_C(0x3333333333333333));
    a = (a+(a>>4))&UINT64_C(0x0f0f0f0f0f0f0f0f);
    return (unsigned)((a*UINT64_C(0x0101010101010101))>>56);
#endif
}
static inline int scalar(word *v, uint32_t len, word *out, int cap) {
    int count=0;
    for(unsigned j=0;j<LANES;++j) {
        word x=v[j],y=v[j+LANES],z=v[j+2*LANES];
        for(uint32_t i=0;i<len;++i) {
            if(bits(x)+bits(y)+bits(z)<=50) {
                if(count==cap)return -1;
                out[count++]=((word)i<<5)+j;
            }
            word a=9*x, b=9*y, c=9*z;
            x=(a&MASK)+(c>>60);
            y=(b&MASK)+(a>>60);
            z=(c&MASK)+(b>>60);
            if ((x|y|z)>MASK) {
                do {
                    a=x; b=y; c=z;
                    x=(a&MASK)+(c>>60);
                    y=(b&MASK)+(a>>60);
                    z=(c&MASK)+(b>>60);
                } while ((x|y|z)>MASK);
            }
            /* All ones could only occur if 5 divided a power of 3. */
        }
        v[j]=x;v[j+LANES]=y;v[j+2*LANES]=z;
    }
    return count;
}
EXPORT int scan_scalar(word *v, uint32_t len, word *out, int cap) {
    return scalar(v,len,out,cap);
}
EXPORT int simd_width(void) {
#ifdef __AVX512VPOPCNTDQ__
    return 8;
#else
    return 1;
#endif
}
EXPORT int scan(word *v, uint32_t len, word *out, int cap) {
#ifdef __AVX512VPOPCNTDQ__
    /* Four independent sets of 8 lanes. If any base-2^60 limb ever
       overflows after the cyclic add, redo the whole batch exactly. */
    typedef __m512i vec;
    const vec mask=_mm512_set1_epi64(MASK);
    const vec cut=_mm512_set1_epi64(50);
    vec any=_mm512_setzero_si512();
    vec x[4],y[4],z[4];
    int count=0;
    for(unsigned r=0;r<4;++r) {
        x[r]=_mm512_loadu_si512(v+8*r);
        y[r]=_mm512_loadu_si512(v+8*r+LANES);
        z[r]=_mm512_loadu_si512(v+8*r+2*LANES);
    }
    for(uint32_t i=0;i<len;++i) {
#if defined(__clang__)
#pragma clang loop unroll(full)
#endif
        for(unsigned r=0;r<4;++r) {
            vec p=_mm512_add_epi64(_mm512_popcnt_epi64(x[r]),_mm512_popcnt_epi64(y[r]));
            p=_mm512_add_epi64(p,_mm512_popcnt_epi64(z[r]));
            unsigned good=_mm512_cmple_epi64_mask(p,cut);
            if(good) {
                while(good) {
                    unsigned b=__builtin_ctz(good);
                    if(count==cap)return scalar(v,len,out,cap);
                    out[count++]=((word)i<<5)+8*r+b;
                    good&=good-1;
                }
            }
            vec a=_mm512_add_epi64(x[r],_mm512_slli_epi64(x[r],3));
            vec b=_mm512_add_epi64(y[r],_mm512_slli_epi64(y[r],3));
            vec c=_mm512_add_epi64(z[r],_mm512_slli_epi64(z[r],3));
            x[r]=_mm512_add_epi64(_mm512_and_si512(a,mask),_mm512_srli_epi64(c,60));
            y[r]=_mm512_add_epi64(_mm512_and_si512(b,mask),_mm512_srli_epi64(a,60));
            z[r]=_mm512_add_epi64(_mm512_and_si512(c,mask),_mm512_srli_epi64(b,60));
            any=_mm512_ternarylogic_epi64(any,x[r],y[r],0xfe);
            any=_mm512_or_si512(any,z[r]);
        }
    }
    if (_mm512_cmpgt_epu64_mask(any,mask))return scalar(v,len,out,cap);
    for(unsigned r=0;r<4;++r) {
        _mm512_storeu_si512(v+8*r,x[r]);
        _mm512_storeu_si512(v+8*r+LANES,y[r]);
        _mm512_storeu_si512(v+8*r+2*LANES,z[r]);
    }
    return count;
#else
    return scalar(v,len,out,cap);
#endif
}
