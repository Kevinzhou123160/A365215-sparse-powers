typedef unsigned int u32;
typedef unsigned long long u64;
#define TOP (BITS-160)
#define MASK ((1u<<TOP)-1u)
#define BASE (1u<<LOW)
extern "C" __global__ void fold(u32 *state,u32 *matches,int steps,u32 cap,int cutoff) {
    const u32 t=blockIdx.x*blockDim.x+threadIdx.x, n=blockDim.x*gridDim.x;
    u32 a=state[t], b=state[t+n], c=state[t+2*n], d=state[t+3*n], e=state[t+4*n], f=state[t+5*n];
    #pragma unroll 2
    for(int k=0;k<steps;++k) {
        if (__popc(a)+__popc(b)+__popc(c)+__popc(d)+__popc(e)+__popc(f)<=cutoff) {
            unsigned i=atomicAdd(matches,1u);
            if (i<cap) {matches[2*i+1]=t;matches[2*i+2]=k;}
        }
        u64 v=(u64)a*3; a=(u32)v;
        v=(u64)b*3+(v>>32); b=(u32)v;
        v=(u64)c*3+(v>>32); c=(u32)v;
        v=(u64)d*3+(v>>32); d=(u32)v;
        v=(u64)e*3+(v>>32); e=(u32)v;
        f=f*3+(u32)(v>>32);
        u32 wrap=(f>>TOP)<<LOW; f&=MASK;
        a+=wrap;
        if (a<wrap) {if (++b==0 && ++c==0 && ++d==0 && ++e==0) ++f;}
        if (f>MASK || (f==MASK && (b&c&d&e)==0xffffffffu && a>=0u-BASE)) {
            a+=BASE; b=c=d=e=f=0;
        }
    }
    state[t]=a; state[t+n]=b; state[t+2*n]=c; state[t+3*n]=d; state[t+4*n]=e; state[t+5*n]=f;
}
