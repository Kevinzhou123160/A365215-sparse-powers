"""Tiny NVRTC/driver adapter. Windows or Linux with NVIDIA CUDA driver and NVRTC."""
from pathlib import Path
import ctypes as C,sys,os
P=C.c_void_p
U=C.c_uint
V=C.c_ulonglong
A=C.c_char_p
S=C.c_size_t
ref=C.byref
here=Path(__file__).resolve().parent
if os.name=='nt':
    cuda=C.WinDLL('nvcuda.dll')
    folder=Path(os.environ.get('NVRTC_HOME',here/'tools'/'nvidia'/'cuda_nvrtc'/'bin'))
    dll=next(p for p in folder.glob('nvrtc64*.dll') if '.alt.' not in p.name)
    key=os.add_dll_directory(str(folder))
    os.environ['PATH']=str(folder)+os.pathsep+os.environ.get('PATH','')
    builtin=C.WinDLL(str(next(folder.glob('nvrtc-builtins*.dll'))))
    rtc=C.WinDLL(str(dll))
else:
    cuda=C.CDLL('libcuda.so.1')
    rtc=C.CDLL(os.environ.get('NVRTC_LIB','libnvrtc.so'))
def check(status):
    if status:
        err=A()
        cuda.cuGetErrorString(status,ref(err))
        raise RuntimeError('CUDA error '+str(status)+str(err.value))
def assert_nv(x):
    if x:raise RuntimeError('NVRTC error '+str(x))
class Device:
    def __init__(self):
        check(cuda.cuInit(0))
        dv=U()
        check(cuda.cuDeviceGet(ref(dv),0))
        ctx=P()
        check(cuda.cuDevicePrimaryCtxRetain(ref(ctx),dv))
        check(cuda.cuCtxSetCurrent(ctx))
        self.ctx=ctx
        self.dv=dv
        buf=C.create_string_buffer(255)
        check(cuda.cuDeviceGetName(buf,255,dv))
        self.name=buf.value.decode()
        a,b=U(),U()
        check(cuda.cuDeviceGetAttribute(ref(a),75,dv))
        check(cuda.cuDeviceGetAttribute(ref(b),76,dv))
        self.arch=str(a.value)+str(b.value)
        self.bufs=[]
    def compile(self,source,kernel='fold',opts=()):
        prog=P()
        assert_nv(rtc.nvrtcCreateProgram(ref(prog),source.encode(),b'fold.cu',0,P(),P()))
        params=['--gpu-architecture=sm_'+self.arch,'--std=c++17',*opts]
        argv=(A*len(params))(*[x.encode() for x in params])
        err=rtc.nvrtcCompileProgram(prog,len(params),argv)
        size=S()
        assert_nv(rtc.nvrtcGetProgramLogSize(prog,ref(size)))
        if size.value>1:
            log=C.create_string_buffer(size.value)
            assert_nv(rtc.nvrtcGetProgramLog(prog,log))
            print(log.value.decode(),flush=True)
        assert_nv(err)
        assert_nv(rtc.nvrtcGetCUBINSize(prog,ref(size)))
        obj=C.create_string_buffer(size.value)
        assert_nv(rtc.nvrtcGetCUBIN(prog,obj))
        assert_nv(rtc.nvrtcDestroyProgram(ref(prog)))
        module=P()
        check(cuda.cuModuleLoadData(ref(module),obj))
        func=P()
        check(cuda.cuModuleGetFunction(ref(func),module,kernel.encode()))
        return func
    def malloc(self,nbytes):
        pointer=V()
        check(cuda.cuMemAlloc_v2(ref(pointer),S(nbytes)))
        self.bufs.append(pointer)
        return pointer
    def write(self,ptr,buf):
        check(cuda.cuMemcpyHtoD_v2(ptr,P(buf.ctypes.data),S(buf.nbytes)))
    def read(self,ptr,buf):
        check(cuda.cuMemcpyDtoH_v2(P(buf.ctypes.data),ptr,S(buf.nbytes)))
    def call(self,kernel,blocks,threads,*args):
        pointers=(P*len(args))(*(C.addressof(t) for t in args))
        check(cuda.cuLaunchKernel(kernel,blocks,1,1,threads,1,1,0,P(),pointers,P()))
        check(cuda.cuCtxSynchronize())
    def close(self):
        for ptr in self.bufs: check(cuda.cuMemFree_v2(ptr))
        self.bufs.clear()
        check(cuda.cuDevicePrimaryCtxRelease(self.dv))
if __name__=='__main__':
    dev=Device()
    print(dev.name,dev.arch)
    print(dev.compile((here/'census.cu').read_text(encoding='utf-8-sig'),opts=['-DBITS=185','-DLOW=5']))
    dev.close()
