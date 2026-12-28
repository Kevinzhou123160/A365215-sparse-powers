"""Complete period scan. numpy + NVRTC."""
from pathlib import Path
import sys,time,argparse,hashlib
from collections import Counter
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from cuda import Device,U
if not __debug__:raise RuntimeError('Assertions must be enabled.')
periods={156:(2157778612080,6,2),180:(287476712523000,5,3)}
def states(n,a,stride,m):
    s=pow(3,a,m)
    mul=pow(3,stride,m)
    values=bytearray(n*24)
    for i in range(n):
        values[24*i:24*i+24]=s.to_bytes(24,'little')
        s=s*mul%m
    return np.frombuffer(values,dtype='<u4').reshape(n,6).T.copy()
def test(dev,kernel,bits,low):
    import random
    g=random.Random(1938)
    m=(1<<bits)-(1<<low)
    n=8192
    def encode(vs):
        return np.frombuffer(b''.join(x.to_bytes(24,'little') for x in vs),dtype='<u4').reshape(n,6).T.copy()
    xs=[g.randrange(m) for _ in range(n)]
    special=[(m+2)//3,m//3-1,2*m//3-1,2*m//3,m-1,0,1,1<<low]
    for offset in range(1,6):
        div=1<<(32*offset)
        special.extend((r*div)//3+h for r in (1,2,3) for h in range(-5,6))
        special.extend(((m+r)//div*div-1) for r in range(2))
        special.extend((1<<(bits-1))+div-h for h in range(1,32))
    xs[:len(special)]=special
    assert max(xs)<m
    data=encode(xs)
    gpu=dev.malloc(data.nbytes)
    hits=np.zeros(1+2*n*25,np.uint32)
    result=dev.malloc(hits.nbytes)
    dev.write(gpu,data)
    for steps in [1,23]:
        passed=[]
        hits.fill(0)
        dev.write(result,hits)
        dev.call(kernel,n//256,256,gpu,result,U(steps),U(n*25),U(50))
        dev.read(result,hits)
        dev.read(gpu,data)
        for j in range(steps):
            passed.extend((i,j) for i,x in enumerate(xs) if x.bit_count()<=50)
            xs=[3*x%m for x in xs]
        assert np.array_equal(data,encode(xs))
        out=hits[1:1+2*hits[0]].reshape(-1,2)
        assert sorted(map(tuple,out))==sorted(passed)
    print('GPU arithmetic test passed',n,len(special),flush=True)
def scan(t,limit=0,n=262144,batch=4096,source='census.cu',tag='',start=0):
    P,b,a=periods[t]
    m=((1<<t)-1)<<b
    assert pow(3,P+a,m)==3**a
    assert n>0 and n%256==0 and batch>0 and n*batch < 2**32
    assert 0<=start<P and limit>=0
    total=min((limit or P),P-start)
    stride=(total+n-1)//n
    tag=tag or ('test' if limit or start else 'all')
    dev=Device()
    kernel=dev.compile((here/source).read_text(encoding='utf-8-sig'),opts=[f'-DBITS={t+b}',f'-DLOW={b}'])
    print(dev.name,dev.arch,'T',t,'b',b,'N',n,'stride',stride,'span',start,total,flush=True)
    test(dev,kernel,t+b,b)
    temp=states(n,a+start,stride,m)
    gpu=dev.malloc(temp.nbytes)
    dev.write(gpu,temp)
    cap=1<<17
    hit=np.zeros(1+cap*2,dtype=np.uint32)
    result=dev.malloc(hit.nbytes)
    hits=[]
    t0=time.perf_counter()
    nextprint=3.
    nextcheck=35.
    used=0
    counts=Counter()
    with (here/f'{tag}{t}.txt').open('w',encoding='ascii') as f:
        while used<stride:
            step=min(batch,stride-used)
            hit[0]=0
            dev.write(result,hit[:1])
            dev.call(kernel,n//256,256,gpu,result,U(step),U(cap),U(50))
            dev.read(result,hit[:1])
            length=int(hit[0])
            assert length<=cap
            if length:
                dev.read(result,hit[:1+2*length])
                for tid,k in hit[1:1+2*length].reshape(-1,2):
                    assert 0<=tid<n and k<step
                    idx=int(tid)*stride+used+int(k)
                    if idx>=total:continue
                    i=idx+a+start
                    x=pow(3,i,m)
                    assert x.bit_count()<=50
                    counts[x.bit_count()]+=1
                    if x>>b:
                        hits.append(i)
                        f.write(str(i)+'\n')
            used+=step
            elapsed=time.perf_counter()-t0
            if elapsed>=nextcheck or used==stride:
                dev.read(gpu,temp)
                assert np.array_equal(temp,states(n,a+start+used,stride,m))
                nextcheck=elapsed+40
            if elapsed>=nextprint or used==stride:
                speed=used*n/elapsed
                print('offset',used,'%.5f%%'%(100*used/stride),len(hits),'hits','%.3f G/s'%(speed/1e9),'%.2f s'%elapsed,'ETA %.1f s'%((stride-used)*n/speed),flush=True)
                f.flush();nextprint=elapsed+30
    dev.close()
    assert len(set(hits))==len(hits)
    out=''.join(str(i)+'\n' for i in sorted(hits)).encode('ascii')
    (here/f'{tag}{t}.sorted.txt').write_bytes(out)
    print('weight including empty high',sorted(counts.items()))
    print('PASS',t,len(hits),'sorted digest',hashlib.sha256(out).hexdigest(),flush=True)
    if total<=50000000:
        check=[]
        x=pow(3,a+start,m)
        for i in range(a+start,a+start+total):
            if x.bit_count()<=50 and x>>b:check.append(i)
            x=x*3%m
        assert sorted(hits)==check
        print('Python check PASS')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('t',type=int)
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--n',type=int,default=262144)
    p.add_argument('--batch',type=int,default=4096)
    p.add_argument('--source',default='census.cu')
    p.add_argument('--tag',default='')
    scan(**vars(p.parse_args()))
