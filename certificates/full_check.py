"""Recompute four numerical certificates for the spin-two periodic gap.
Use the extracted standalone distribution. No network or GPU is needed.
This is a numerical certificate checker, separate from the Lean proof.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor,as_completed
from datetime import datetime,timezone
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

if not __debug__ or sys.version_info<(3,11):
    raise RuntimeError("Use Python 3.11 or later, with assertions enabled")
home=Path(__file__).resolve().parent
base=home/"inputs"
middle=base/"2026-12-12_yuand17_2236626c"
trial=base/"2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json"
boundary=base/"2026-12-01_yuand17_ad16b1b8/workers/bootstrap/covariant137.json"
proposals=home/"proposals"
python=[sys.executable,"-B","-u"]
gcc=["g++","-O3","-std=c++20","-march=native"]
so=["-shared","-fPIC"]
omp=["-fopenmp"]
checked=["-fsanitize=signed-integer-overflow","-fno-sanitize-recover=all"]


def sha(p):
    with open(p,"rb") as fp:
        return hashlib.file_digest(fp,"sha256").hexdigest()


def sanity():
    import numpy,scipy
    assert sys.platform=="linux" and sys.byteorder=="little"
    print("environment",sys.version,numpy.__version__,scipy.__version__)
    for row in (home/"SHA256SUMS").read_text().splitlines():
        h,name=row.split("  ",1)
        assert sha(home/name)==h,name
    assert len(list(proposals.glob("*/*.npz")))==83
    print("input and program hashes verified")


def stamp():
    return datetime.now(timezone.utc).strftime("%FT%TZ")


def run(label,cwd,cmd,threads=1,blas=False):
    launch=stamp()
    tic=time.monotonic()
    env=os.environ.copy()
    env.update(MKL_NUM_THREADS=str(threads if blas else 1),OMP_NUM_THREADS=str(threads),
               OPENBLAS_NUM_THREADS=str(threads if blas else 1),MKL_THREADING_LAYER="GNU",
               OMP_DYNAMIC="FALSE",MKL_DYNAMIC="FALSE",BLIS_NUM_THREADS="1",PYTHONPATH="",
               CUDA_VISIBLE_DEVICES="",PYTHONNOUSERSITE="1",PYTHONDONTWRITEBYTECODE="1",
               PYTHONOPTIMIZE="",HOME=str(tmp),TMPDIR=str(tmp),XDG_CACHE_HOME=str(tmp),
               PYTHON=sys.executable)
    for key in ["PYTHONHOME","MKL_INTERFACE_LAYER"]:
        env.pop(key,None)
    command=list(map(str,cmd))
    with (out/(label+".log")).open("x",encoding="utf-8") as log:
        print("cwd",cwd,"threads",threads,"cmd",command,file=log,flush=True)
        proc=subprocess.Popen(command,cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT)
        print(launch,"start",label,proc.pid,flush=True)
        code=proc.wait()
    rec=dict(task=label,command=command,pid=proc.pid,threads=threads,start=launch,finish=stamp(),
             status=code,seconds=round(time.monotonic()-tic,3),sha256=sha(out/(label+".log")))
    (out/(label+".status")).write_text(json.dumps(rec,indent=1)+"\n")
    print(stamp(),"end",label,code,rec["seconds"],flush=True)
    if code!=0:
        raise RuntimeError(f"{label} exited with status {code}. See {out/(label+'.log')}")


def heat(threads):
    here=src/"Heat"
    run("thermal-blocks",here,["bash","run.sh",boundary,out/"thermal",threads])
    run("thermal-trace",here,python+["verify.py",out/"thermal"])
    run("thermal-invariants",here,python+["crosscheck.py",boundary,out/"thermal"])


def dense(threads):
    here=src/"Transfer"
    links=["-llapack","-lblas"]
    libs=Path(sys.prefix)/"lib"
    if (libs/"libmkl_rt.so").is_file() and not opt.system_lapack:
        links=["-L"+str(libs),"-Wl,-rpath,"+str(libs),"-lmkl_rt"]
    flags=["-mprefer-vector-width=512"] if os.uname().machine=="x86_64" else []
    run("build-gram",here,gcc+flags+omp+so+["gram_cpu.cpp",*links,"-o","libgram.so"])
    run("build-deflator",here,gcc+checked+so+["deflate.cpp","-o","libdeflate.so"])
    run("ordinary",here,python+["cpu_dense.py",base,proposals,out/"ordinary"],threads,True)


def other(threads):
    here=src/"Lower"
    run("coefficient-budget",here,python+["path_bound.py"])
    run("build-seed",here,gcc+omp+["seed10.cpp","-o","seed"])
    run("seed",here,["./seed"],threads=min(threads,6))
    run("build-short",here,gcc+so+omp+["products_cpu.cpp","-o","products.so"])
    run("short",here,python+["short_direct.py",middle/"checks/p111_36.json",out/"short.json"],threads)
    run("local-norms",here,python+["local_norm.py",trial,middle/"workers/energy/frozen_gauge.json"])
    u=src/"Upper"
    w=home/"witness.json.gz"
    if opt.regenerate_upper:
        w=out/"witness.json.gz"
        run("propose-upper",u,python+["check_upper.py",trial,w,"--make",864])
    run("stationary",u,python+["-S","check_upper.py",trial,w])
    here=src/"Transfer"
    for kind in ("middle","response"):
        run(kind,here,python+["batch.py",base,proposals,out/kind,kind,"--jobs",threads],threads=1)


def final():
    h=src/"Transfer"
    combined=out/"combined"
    run("assemble",h,python+["assemble.py",combined,proposals,out/"response",
          "--gram",out/"ordinary","--middle",out/"middle"])
    run("energy",src/"Lower",python+["lower.py","--round",middle,"--short",out/"short.json",
        "--middle",combined/"middle","--blocks",combined/"blocks.json",
        "--responses",combined/"responses.json","--output",out/"endpoints.json"])
    for f,mark in [
        ("thermal-trace","PASS all 1250 physical and 63 auxiliary measurement records"),
        ("seed","PASS rho(80I-2h_10)"),("local-norms","PASS W/DW unrounded local bounds"),
        ("stationary","PASS x_2496"),("energy","PASS all 66 signs"),
        ("ordinary","PASS CPU Gram checks"),("coefficient-budget","PASS total paths inspected")]:
        assert mark in (out/(f+".log")).read_text(),f
    obj=json.loads((out/"endpoints.json").read_bytes())
    vals=obj["tests"]
    assert Q(vals["224"]["target"])==-Q(".00132") and Q(vals["312"]["target"])==-Q(".000261")
    assert len(vals)==33 and min(min(x["margin_floor_1e12"]) for x in vals.values())>0
    assert Q(obj["long_audit"]["rayleigh_2496"][1])<0
    for f in ("thermal-trace","stationary","energy"):
        print("\n"+f)
        for t in (out/(f+".log")).read_text().splitlines():
            if t.startswith(("direct A8","denominator","x2496","2496 direct"," 224 "," 312 ","PASS ")):
                print(t)
    print("PASS four finite inequalities: F224(8) < 67.3; x224 > -0.00132; x312 > -0.000261; x2496 < 0.")
    print("The numerical implications use the fixed-size and spatial estimates in the proof.")


if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("out",type=Path,help="new directory for results and logs")
    a.add_argument("--jobs",type=int,default=6)
    a.add_argument("--system-lapack",action="store_true",help="prefer the system LP64 LAPACK and BLAS")
    a.add_argument("--regenerate-upper",action="store_true",help="also regenerate the stationary witness")
    opt=a.parse_args()
    assert 1<=opt.jobs<=64
    start=time.monotonic()
    sanity()
    out=opt.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    print(stamp(),"run PID",os.getpid(),"output",out,flush=True)
    with tempfile.TemporaryDirectory(prefix="build-",dir=out) as path:
        tmp=Path(path)
        src=tmp/"code"
        for folder in ("Transfer","Heat","Upper","Lower"):
            target=src/folder
            target.mkdir(parents=True)
            for file in (home/folder).iterdir():
                if file.suffix in (".sh",".py",".cpp"):
                    shutil.copyfile(file,target/file.name)
        run("build-transfer",src/"Transfer",gcc+checked+so+["fixed.cpp","-o","libfixed.so"])
        if opt.jobs<3:
            for routine in (dense,other,heat):
                routine(opt.jobs)
        else:
            # Three independent workloads. Each proposal BLAS is single threaded.
            d=opt.jobs//2
            h=(opt.jobs-d)//2
            with ThreadPoolExecutor(3) as pool:
                fs=[pool.submit(dense,d),pool.submit(heat,h),pool.submit(other,opt.jobs-d-h)]
                for future in as_completed(fs):
                    future.result()
        final()
    print(stamp(),"seconds",round(time.monotonic()-start,2))
    (out/"OK").write_text("verified all four finite inputs\n")

