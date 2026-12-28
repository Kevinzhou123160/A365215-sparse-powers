// Independent scan of the 180-bit folding period.
// State digits are in base 2^18. Each thread fixes k modulo 8.
// Write 3^k = ell + 32*H. Then H(k+8)=6561*H(k) + 205*ell,
// with ell the same for k and k+8.
typedef unsigned int u;
constexpr u mask=(1u<<18)-1;
extern "C" __global__ void step8(u *states, u *hits, u cnt, u cap) {
    const u id=blockIdx.x*blockDim.x+threadIdx.x, N=blockDim.x*gridDim.x;
    u y[10];
    #pragma unroll
    for(int j=0;j<10;++j)y[j]=states[N*j+id];
    const u l=states[10*N+id];
    const u adj=205*l;
    const u threshold=50-__popc(l);
    #pragma unroll 2
    for(u i=0;i<cnt;++i) {
        u s=0;
        #pragma unroll
        for(int j=0;j<10;++j)s+=__popc(y[j]);
        if (s<=threshold && s!=0) {
            u k=atomicAdd(hits,1u);
            if(k<cap){hits[2*k+1]=id;hits[2*k+2]=i;}
        }
        u carry=adj;
        #pragma unroll
        for(int j=0;j<10;++j) {
            u v=y[j]*6561u+carry;
            carry=v>>18;
            y[j]=v&mask;
        }
        u low=y[0]+carry;
        y[0]=low&mask;
        y[1]+=(low>>18);
        if(y[1]>mask) {
            #pragma unroll
            for(int j=1;j<9;++j) {
                y[j+1]+=y[j]>>18;
                y[j]&=mask;
            }
            y[0]+=y[9]>>18;
            y[9]&=mask;
        }
        if (y[0]==mask) {
            u same=mask;
            #pragma unroll
            for(int j=1;j<10;++j)same &= y[j];
            if(same==mask) {
                #pragma unroll
                for(int j=0;j<10;++j)y[j]=0;
            }
        }
    }
    #pragma unroll
    for(int j=0;j<10;++j)states[id+N*j]=y[j];
}
