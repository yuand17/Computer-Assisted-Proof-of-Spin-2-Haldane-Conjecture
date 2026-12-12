"""Regenerate the finite checks on Linux without any saved measurement record.

Use a fresh output directory, e.g.
  python -B replay/rebuild.py --out "$PWD/scratch/reproduction" --jobs 8
With AVX-512F and g++, add --simd for faster signed integer products.
--list prints the repository files used, including the three older inputs.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT.parent
D1 = "2026-12-01_yuand17_ad16b1b8"
D10 = "2026-12-10_yuand17_10de5579"
D12 = ROOT.name

# No measurement directory, historical energy output or fitted energy here.
# The .txt files supply proposed intervals for re-verification at eight sites.
inputs = [
    f"{D1}/workers/bootstrap/covariant137.json",
    f"{D1}/workers/variational/stationary_trial.py",
    f"{D10}/workers/field26/energy/trial_further.json",
]
def add(directory, names):
    inputs.extend(f"{D12}/{directory}/{f}" for f in names.split())

add("replay","rebuild.py build_step.py long_signs.py intdot.cpp intdot.py strict.py warm_int.py")
add("checks","b988.json p111_36.json coupling.py directed.py")
add("workers/relay2","angular.py balls.py endpoint.py matrix.py suggest.py test_balls.py")
add("workers/local","magnetic.py short_box.py short_rings.py audit_eight.py lyapunov10.py warm6.py link_singlet.py")
add("workers/energy","""core.py magnetic.py contours.py four_circles.py header6.py index_checks.py
integer_blocks.py interior6.py jets.py low_initial.py low_tables.py measure4.py measure4b.py
measure6.py proposal6.py rational.py skeleton.py split6.py tile_ops.py wide6.py
frozen_gauge.json frozen_heads.json frozen_low.json frozen_tables4.json""")
add("workers/review","""ten_independent.py stationary_recheck.py geometry_recheck.py
positive_cone.py positive_abs.py scalar_transfer.py jet_recheck.py roundoff_recheck.py
shuffle_gram.py split_guard.py""")
add("workers/sources","physical_low.py eight_m0.txt eight_m1.txt")
add("workers/pressure2","pressure_signs.py small_seams.py one_width.py warm_compression.py one_sign.py")
add("workers/powers2","plain.py")
add("workers/long2","recheck.py")
assert len(inputs)==len(set(inputs))

def stamp():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def read(path):
    def unique(rows):
        m = dict(rows)
        assert len(m)==len(rows)
        return m
    return json.loads(path.read_bytes(),object_pairs_hook=unique)


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path,data):
    with path.open("x",encoding="utf8") as f:
        json.dump(data,f,sort_keys=True,indent=1)
        f.write("\n")


def prepare(out,simd):
    # The sources and the output tree must be separate. Refuse pre-existing data.
    out.mkdir(parents=True,exist_ok=False)
    for d in ["tmp","logs","cache"]:
        (out/d).mkdir()
    env = os.environ.copy()
    for name in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS",
                 "NUMEXPR_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
        env[name] = "1"
    env.update(TMPDIR=str(out/"tmp"),TMP=str(out/"tmp"),TEMP=str(out/"tmp"),HOME=str(out),
               XDG_CACHE_HOME=str(out/"cache"),PYTHONPYCACHEPREFIX=str(out/"cache"),
               PYTHONNOUSERSITE="1",PYTHONDONTWRITEBYTECODE="1",PYTHONPATH="",PYTHONOPTIMIZE="",
               MKL_DYNAMIC="FALSE",OMP_DYNAMIC="FALSE",CUDA_VISIBLE_DEVICES="",
               USE_SIGNED_SIMD=str(int(simd)),PYTHONUTF8="1")
    os.environ.update(env)
    from inspect import signature
    from scipy.sparse.linalg import gmres
    import scipy, numpy, psutil
    old = "tol" in signature(gmres).parameters
    info = dict(python=sys.version,numpy=numpy.__version__,scipy=scipy.__version__,
                psutil=psutil.__version__,simd=simd,started=stamp(),inputs={})
    for name in inputs:
        orig = BASE/name
        dest = out/name
        assert orig.is_file() and orig.resolve().is_relative_to(BASE)
        dest.parent.mkdir(parents=True,exist_ok=True)
        raw = orig.read_bytes()
        if name.endswith(".py"):
            # Only the Linux reading of peak memory and the solver tolerance name.
            txt = raw.decode("utf8").replace("psutil.Process().memory_info().peak_wset",
                "(1024*__import__('resource').getrusage(__import__('resource').RUSAGE_SELF).ru_maxrss)")
            if old:
                txt = re.sub(r"(\bgmres\([^\n]*?)\brtol\s*=",r"\1tol=",txt)
            raw = txt.encode("utf8")
        with dest.open("xb") as f:
            f.write(raw)
        info["inputs"][name]=[sha(orig),sha(dest)]
    here = out/D12
    (here/"scratch/energy").mkdir(parents=True)
    if simd:
        assert "avx512f" in Path("/proc/cpuinfo").read_text()
        cmd = ["g++","-O3","-std=c++17","-fPIC","-shared","-mavx512f",
               "replay/intdot.cpp","-o",str(out/"tmp/intdot.so")]
        subprocess.run(cmd,env=env,cwd=here,check=True)
        info.update(compiler=subprocess.check_output(["g++","--version"],env=env,text=True).splitlines()[0],
                    kernel=sha(out/"tmp/intdot.so"))
    write(out/"manifest.json", info)
    return here,env


class Runner:
    def __init__(self, folder, env):
        self.root=folder
        self.logs=folder.parent/"logs"
        self.env=env
        self.energy=folder/"workers/energy"

    def command(self, name, *args):
        path=self.logs/(name+".log")
        cmd=[sys.executable,"-B","-u",*map(str,args)]
        timer=time.monotonic()
        with path.open("x",encoding="utf8") as f:
            run=subprocess.Popen(cmd,cwd=self.root,env=self.env,stdout=f,stderr=subprocess.STDOUT)
            print(stamp(),"START",name,run.pid,*cmd[3:],flush=True)
            rc=run.wait()
        elapsed=time.monotonic()-timer
        print(stamp(),"FINISH",name,run.pid,rc,round(elapsed,3),flush=True)
        write(path.with_suffix(".json"),dict(command=cmd[3:],pid=run.pid,status=rc,
                                              seconds=round(elapsed,3),sha256=sha(path)))
        if rc!=0:
            raise RuntimeError(f"{name} failed ({rc})\n{path.read_text()[-1500:]}")
        return path

    def segment(self,i,lo,hi):
        # The paths are disjoint even when these tasks run in parallel.
        sel=("--low",lo,"--high",hi)
        self.command(f"propose{i}","workers/relay2/suggest.py",*sel)
        routine = ("replay/intdot.py","relay") if self.env["USE_SIGNED_SIMD"]=="1" else (
                   "workers/relay2/matrix.py",)
        self.command(f"measure{i}",*routine,*sel,"--tag","records","--seconds",72000)

    def collect(self):
        # Reassemble only the freshly written observations. Check the disjoint
        # union again below in long_signs using the physical multiplicities.
        common=None
        ob,ex={},{}
        for i in range(6):
            part=read(self.energy/f"ob{i}.json")
            rows=part.pop("blocks")
            if common is None:
                common=part
            assert common==part and set(rows).isdisjoint(ob)
            ob.update(rows)
            rows=read(self.energy/f"ex{i}.json")
            assert set(rows).isdisjoint(ex)
            ex.update(rows)
        assert len(ob)==42 and len(ex)==38 and all(v["complete"] is True for v in ex.values())
        write(self.energy/"integer_blocks.json",dict(**common,blocks=ob))
        write(self.energy/"integer4.json",ex)
        lines=(self.logs/"aux.log").read_text().splitlines()
        m=[line.split() for line in lines if line.startswith("M ")]
        assert len(m)==3 and [row[1] for row in m]==["0","1","2"]
        assert F(m[0][3])<=F("2.06297690") and F(m[1][2])>=F("2.09653454")
        assert F(m[2][3])<=F("2.13083802")
        self.command("164","workers/relay2/endpoint.py","--short",self.logs/"short.log",
                     "--records","workers/relay2/records","--terminal",164)
        self.command("224_312","replay/build_step.py","signs")
        self.command("pressure","workers/pressure2/one_sign.py")
        self.command("propagate","replay/build_step.py","propagate")

    def run(self,jobs):
        if self.env["USE_SIGNED_SIMD"]=="1":
            self.command("intdot","replay/intdot.py","test")
        self.command("arithmetic","workers/relay2/test_balls.py")
        flags=("--record","--seconds",10800)
        first=read(self.energy/"frozen_heads.json")["locations"]
        ranked=sorted(first,key=lambda k:-abs(F(first[k]["center"])))
        assert len(ranked)==38
        steps = []
        def task(name,*args):
            steps.append((self.command,(name,*args)))
        step = "replay/build_step.py"
        # Long tasks first, then smaller jobs to occupy any free cores.
        for i in range(6):
            task("ex"+str(i),step,"response",*ranked[i::6],"--archive","--output",f"ex{i}.json",*flags)
        for i,spins in enumerate([(0,*range(7,21)),(1,6),(2,),(3,),(4,),(5,)]):
            task("ob"+str(i),step,"ordinary",*spins,"--output",f"ob{i}.json",*flags)
        for i,(l,h) in enumerate([(0,1),(2,2),(3,3),(4,4),(5,6),(7,18)]):
            steps.append((self.segment,(i,l,h)))
        task("aux",step,"boundary")
        task("eight",step,"physical")
        task("seed","workers/review/ten_independent.py")
        task("short","workers/local/short_rings.py")
        task("ladders",step,"ladders")
        task("geometry","workers/review/geometry_recheck.py")
        task("cone","workers/review/positive_cone.py")
        task("absolute","workers/review/positive_abs.py")
        task("tiles","workers/sources/physical_low.py")
        task("shuffle","workers/review/shuffle_gram.py","--lower")
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks=[pool.submit(f,*args) for f,args in steps]
            errors=[]
            for future in as_completed(tasks):
                try:
                    future.result()
                except Exception as e:
                    print("FAIL",repr(e),flush=True)
                    errors.append(e)
            if errors:
                raise RuntimeError(f"{len(errors)} failing tasks, no certificate")
        self.collect()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list",action="store_true")
    parser.add_argument("--out",type=Path)
    parser.add_argument("--simd",action="store_true")
    parser.add_argument("--jobs",type=int,default=2)
    args=parser.parse_args()
    if args.list:
        for f in inputs:
            assert (BASE/f).is_file(),f
            print("research/integer-spin/"+f)
        return
    assert sys.platform.startswith("linux") and 1<=args.jobs<=32
    if args.out is None:
        parser.error("Choose a new directory with --out")
    os.umask(0o077)
    tic=time.monotonic()
    root,env=prepare(args.out.resolve(),args.simd)
    run=Runner(root,env)
    try:
        run.run(args.jobs)
    finally:
        for d in ["tmp","cache"]:
            # Empty only the two directories allocated by this fresh call.
            path=root.parent/d
            assert path.resolve()==path and path.parent==args.out.resolve()
            shutil.rmtree(path)
    print((run.logs/"propagate.log").read_text().strip())
    print("PASS: fresh finite checks through the ordinary-purity implication",
          "elapsed_s",round(time.monotonic()-tic,3),flush=True)


if __name__=="__main__":
    main()
