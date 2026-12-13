"""Single-host CPU alternative. libgram.so must be built from gram_cpu.cpp."""
import argparse
import os
import time
from dense import Engine,gram,test,np,Path,json
from dense import ordinary


def main():
    p=argparse.ArgumentParser()
    p.add_argument("base",type=Path)
    p.add_argument("scratch",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--one",nargs=3,type=int)
    opt=p.parse_args()
    print("CPU, PID",os.getpid(),"OMP_NUM_THREADS",os.getenv("OMP_NUM_THREADS"),time.ctime(),flush=True)
    opt.out.mkdir(exist_ok=False)
    test()
    rng=np.random.default_rng(90173)
    for n in (3,47,96,101,192):
        z=rng.integers(-500000,500000,size=(n,n),dtype=np.int32)
        for sign in (0,1,-1):
            _,mem=gram(z if not sign else z+z.T,sign,True)
            assert mem==0
    print("CPU integer checks agree with Python integers for 15 matrices",flush=True)
    for dim in (1573,988):
        if opt.one and dim!=opt.one[0]:
            continue
        en=Engine(opt.base,dim)
        result={}
        for (s,e),n in sorted(en.dims.items(),key=lambda kv:-kv[1]):
            if opt.one and opt.one[1:]!=[s,e] or dim==988 and not n:
                continue
            data=ordinary(en,opt.base,opt.scratch,s,e)
            assert data.get("measured_gpu_alloc_bytes",0)==0
            result[f"{s}:{e}"]=data
            with (opt.out/f"{dim}_{s}_{e}.json").open("x") as f:
                json.dump(data,f,default=str)
        assert len(result)==(1 if opt.one else (42 if dim==1573 else 37))
        with (opt.out/f"blocks{dim}.json").open("x") as f:
            json.dump({"blocks":result},f,indent=1,default=str)
    print("PASS CPU Gram checks",flush=True)


if __name__=="__main__":
    main()

