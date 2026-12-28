"""Recheck the 180-period scan independently. Only CUDA adapter shared."""
import sys,hashlib,time
from pathlib import Path
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from cuda import Device,U
if not __debug__:raise RuntimeError('Run with assertions enabled.')
L=3
M=2**180-1
P=287476712523000
assert P%8==0 and pow(3,8,32)==1 and pow(3,P+L,32*M)==27
def pack(hs,ls):
    # transpose and split integer array into 10 base-2^18 digits
    x=np.empty((11,len(hs)),np.uint32)
    for j in range(10):
        x[j,:]=[(a>>(18*j))&262143 for a in hs]
    x[10,:]=ls
    return x
def seeds(n,stride,offset):
    hs=[];ls=[]
    step=pow(3,8*stride,M)
    for r in range(8):
        x=pow(3,L+r+8*offset,M)
        l=pow(3,L+r,32)
        for j in range(n//8):
            hs.append(((x-l)<<(180-5))%M)
            ls.append(l)
            x=x*step%M
    return pack(hs,ls)
def spot(dev,func):
    import random
    g=random.Random(50180)
    n=8192
    hs=[g.randrange(M) for _ in range(n)]
    ls=[g.randrange(32) for _ in range(n)]
    for j in range(1000):
        l=ls[j]
        # Near each end of wrap and near short carry boundaries.
        a=(M+1)*(j%47)
        if j%3==0:a-=1<<(18*(j%10))
        hs[j]=((a-205*l)//6561+g.randrange(-2,4))%M
    for j in range(1000,1100):
        hs[j]=g.getrandbits(40)
    hs[0:4]=[0,M-1,0,1]
    ls[0:4]=[0,31,27,1]
    data=pack(hs,ls)
    x=dev.malloc(data.nbytes)
    dev.write(x,data)
    hits=np.zeros(n*65,np.uint32)
    r=dev.malloc(hits.nbytes)
    for cnt in [1,2,31]:
        hits.fill(0)
        dev.write(r,hits)
        dev.call(func,n//128,128,x,r,U(cnt),U(32*n))
        dev.read(x,data)
        dev.read(r,hits)
        expected=[]
        for j in range(cnt):
            expected.extend((i,j) for i,(h,l) in enumerate(zip(hs,ls)) if h and h.bit_count()+l.bit_count()<=50)
            hs=[(6561*h+205*l)%M for h,l in zip(hs,ls)]
        assert np.array_equal(data,pack(hs,ls))
        assert sorted(map(tuple,hits[1:1+2*int(hits[0])].reshape(-1,2)))==sorted(expected)
    print('multiplication tests passed',n,'lanes')

def run(size,n=262144,batch=3072):
    assert 0<size<=P and n>0 and n%256==0 and size%8==0
    assert batch>0 and n*batch < 2**32
    length=(size+n-1)//n
    dev=Device()
    func=dev.compile((here/'stride.cu').read_text(encoding='utf-8-sig'),kernel='step8')
    spot(dev,func)
    state=seeds(n,length,0)
    x=dev.malloc(state.nbytes)
    dev.write(x,state)
    cap=65536
    buf=np.zeros(1+2*cap,np.uint32)
    hits=dev.malloc(buf.nbytes)
    out=[]
    t0=time.perf_counter()
    nextLog=4.
    nextTest=90.
    for first in range(0,length,batch):
        cnt=min(batch,length-first)
        buf[0]=0
        dev.write(hits,buf[:1])
        dev.call(func,n//128,128,x,hits,U(cnt),U(cap))
        dev.read(hits,buf[:1])
        num=int(buf[0])
        assert num<=cap
        if num:
            dev.read(hits,buf[:1+num*2])
            for h,b in buf[1:1+num*2].reshape(-1,2):
                s,j=divmod(int(h),n//8)
                assert s<8 and b<cnt
                idx=s+8*(j*length+first+int(b))
                if idx<size:
                    i=L+idx
                    w=pow(3,i,32*M)
                    assert w>=32 and w.bit_count()<=50
                    out.append(i)
        completed=first+cnt
        elapsed=time.perf_counter()-t0
        if elapsed>=nextTest or completed==length:
            dev.read(x,state)
            assert np.array_equal(state,seeds(n,length,completed))
            nextTest=elapsed+90.
        if elapsed>=nextLog or completed==length:
            rate=n*completed/elapsed/1e9
            print('%.4f%%'% (completed*100/length),completed,len(out),'%.2f G/s'%rate,'elapsed %.1f'%elapsed,'eta %.1f'%(elapsed*(length-completed)/completed),flush=True)
            nextLog=elapsed+45.
    dev.close()
    assert len(set(out))==len(out)
    text=''.join(str(i)+'\n' for i in sorted(out)).encode()
    print('PASS stride8',len(out),hashlib.sha256(text).hexdigest())
    if size==P:
        (here/'stride180.txt').write_bytes(text)
        ref = here/'all180.sorted.txt'
        if not ref.is_file():
            ref = here.parent/'data'/'all180.sorted.txt'
        assert text==ref.read_bytes()
        print('PASS exact equality with unit-stride list')
    if size<=10000000:
        x=27
        truth=[]
        for j in range(L,L+size):
            if x>=32 and x.bit_count()<=50:truth.append(j)
            x=x*3%(M*32)
        assert sorted(out)==truth
        print('direct CPU check passed')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else P)
