"""Portable C11 reconstruction of the period list, independent of CUDA.

Group index offsets as 2*(r*L+i)+e, r=0..15, e=0,1, i=0..L-1.
Inputs and end states are checked by Python integers in every batch.
"""
import argparse, ctypes as C, hashlib, os, random, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
if not __debug__: raise RuntimeError('Use Python without -O.')
HERE = Path(__file__).resolve().parent
P = 287476712523000
N = 2**180-1
MASK = 2**60-1
LIMBS = 32*3
T = C.c_uint64
assert pow(3,P+3,N*32)==27 and N%5==0

def pack(xs):
    assert len(xs)==32
    return (T*LIMBS)(*((x>>p)&MASK for p in (0,60,120) for x in xs))

def load(path):
    lib=C.CDLL(str(path.resolve()))
    for f in (lib.scan,lib.scan_scalar):
        f.argtypes=[C.POINTER(T),C.c_uint32,C.POINTER(T),C.c_int]
        f.restype=C.c_int
    print('SIMD width',lib.simd_width(),flush=True)
    g=random.Random(180)
    probes=0
    # Boundary values force carry propagation, including a wrap.
    for r in range(16):
        a=[g.randrange(1,N) for _ in range(32)]
        a[:8]=[N-1,1,MASK,1<<60,1<<120,27,3**67,(MASK<<120)+(MASK<<60)+1]
        for j in range(8,19):
            d=(1<<(60*(1+j%3)))//9
            a[j]=((d+g.randrange(-2,3))%N) or 1
        a=[x if x%5 else x+1 for x in a]
        n=257
        expected=[]
        b=a[:]
        for i in range(n):
            expected.extend(i*32+j for j,x in enumerate(b) if x.bit_count()<=50)
            b=[9*x%N for x in b]
        for f in (lib.scan,lib.scan_scalar):
            v=pack(a)
            buf=(T*(32*n))()
            m=f(v,n,buf,len(buf))
            assert list(v)==list(pack(b))
            assert m==len(expected) and sorted(buf[:m])==expected
        probes+=len(a)*n
    print('Python comparisons passed',probes,'positions on each kernel',flush=True)
    return lib

def job(lib,start,stop):
    size=stop-start
    width=(size+31)//32
    assert 0 < width < 2**32 and 0<=start<stop<=P
    first=3+start
    q=pow(9,width,N)
    z=pow(3,first,N)
    seeds=[]
    for _ in range(16):
        seeds.extend((z,z*3%N))
        z=z*q%N
    state=pack(seeds)
    out=(T*65536)()
    cnt=lib.scan(state,width,out,len(out))
    assert 0<=cnt<=len(out)
    assert list(state)==list(pack([a*q%N for a in seeds]))
    found=[]
    for w in out[:cnt]:
        i,lane=divmod(w,32)
        row,parity=divmod(lane,2)
        assert 0<=i<width
        pos=2*(row*width+i)+parity
        if pos>=size: continue
        k=first+pos
        x=pow(3,k,32*N)
        assert (x%N).bit_count()<=50
        if x>=32 and x.bit_count()<=50:found.append(k)
    assert len(found)==len(set(found))
    return start,stop,cnt,sorted(found)

def run(lib,begin,total,threads,width,output,shard=None):
    assert 0<=begin<P and 0<total<=P-begin and 1<=threads<=256 and 0<width<=2**30
    end=begin+total
    if shard: assert shard.is_file() or not shard.exists()
    intervals=[(i,min(i+width*32,end)) for i in range(begin,end,width*32)]
    assert len(intervals)<2000000
    done=start=begin
    hits=[]
    raw=0
    first=time.perf_counter()
    nextlog=3
    print('range',begin,end,'threads',threads,'batches',len(intervals),'width',width,flush=True)
    handle=shard.open('w',encoding='ascii') if shard else None
    with ThreadPoolExecutor(max_workers=threads) as workers:
        for a,b,count,out in workers.map(lambda ab:job(lib,*ab),intervals):
            assert a==done and b>a and (not out or (a+3<=out[0]<=out[-1]<b+3))
            done=b
            hits.extend(out)
            raw+=count
            if handle: print(a,b,count,*out,file=handle,flush=True)
            elapsed=time.perf_counter()-first
            if elapsed>=nextlog or done==end:
                n=done-start
                print('%.4f%%'%(100*n/total),'intermediate',raw,'hits',len(hits),
                      '%.3f G/s'%(n/elapsed/1e9),'seconds %.2f'%elapsed,
                      'eta %.1f'%((total-n)*elapsed/n),flush=True)
                nextlog=elapsed+120
    if handle:handle.close()
    assert done==end and hits==sorted(set(hits))
    data=''.join(str(i)+'\n' for i in hits).encode('ascii')
    print('Result',len(hits),'digest',hashlib.sha256(data).hexdigest(),flush=True)
    output.write_bytes(data)
    ref=HERE.parent/'data'/'all180.sorted.txt'
    if ref.is_file():
        known=[i for i in map(int,ref.read_bytes().split()) if begin+3<=i<end+3]
        assert hits==known
        print('Exact agreement on',total,'exponents',flush=True)
    if total<=20000000:
        a=pow(3,begin+3,32*N)
        expect=[]
        for j in range(begin+3,end+3):
            if a>=32 and a.bit_count()<=50:expect.append(j)
            a=a*3%(32*N)
        assert hits==expect
        print('Direct reference scan passed',flush=True)
    return hits

if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('library',type=Path)
    arg.add_argument('--threads',type=int,default=4)
    arg.add_argument('--width',type=int,default=2**28)
    arg.add_argument('--start',type=int,default=0)
    arg.add_argument('--size',type=int,default=P)
    arg.add_argument('--output',type=Path,default=Path('cpu180.txt'))
    arg.add_argument('--shard',type=Path,help='Optional per-batch output, overwritten on each run')
    args=arg.parse_args()
    lib=load(args.library)
    assert (args.output.resolve()!=(HERE.parent/'data'/'all180.sorted.txt').resolve())
    run(lib,args.start,min(P-args.start,args.size),args.threads,args.width,args.output,args.shard)
