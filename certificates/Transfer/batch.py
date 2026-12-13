"""Run independent measurements. Cached proposals may come from any previous solver.
Use -B, assertions, and one BLAS thread. The output directory must be new.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor,as_completed
import datetime
import json
import os
from pathlib import Path
import resource
import sys
import time
from reduced import ROOT,read


def run_item(base,scratch,output,kind,item):
    start=time.monotonic()
    with (output/(item.replace(":","_")+".log")).open('x') as log:
        prev=sys.stdout
        sys.stdout=log
        try:
            from engine import Engine
            if kind=="response":
                from response import one
                global e1573
                if "e1573" not in globals():
                    e1573=Engine(base,1573)
                entry=one(e1573,base,scratch,item,all_pairs=True)
                tag=item.replace(":","_")
            else:
                from middle import measure
                global e988
                if "e988" not in globals():
                    e988=Engine(base,988)
                s,e=map(int,item.split(":"))
                entry=measure(e988,scratch,s,e)
                tag=f"s{s}e{e}"
            with (output/(tag+".json")).open('x') as f:
                json.dump(entry,f,default=str,indent=1)
        finally:
            sys.stdout=prev
    return {"job":item,"pid":os.getpid(),"seconds":round(time.monotonic()-start,2),
            "peak_process_KiB":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("base",type=Path)
    a.add_argument("scratch",type=Path)
    a.add_argument("out",type=Path)
    a.add_argument("kind",choices=["middle","response"])
    a.add_argument("--jobs",type=int,required=True)
    a.add_argument("--only",nargs="+",help="only listed labels")
    args=a.parse_args()
    args.out.mkdir(exist_ok=False)
    h=read(args.base/ROOT/"workers/energy/frozen_heads.json")
    tasks=list(h["locations"]) if args.kind=="response" else [
        f"{i}:{j}" for i in range(19) for j in (-1,1) if (i,j)!=(18,-1)]
    if args.only:
        assert set(args.only) <= set(tasks)
        tasks=[i for i in tasks if i in args.only]
    tasks.sort(key=lambda k:-int(k.split(":")[0]) if args.kind=="response"
               else abs(2-int(k.split(":")[0])))
    print("arguments",sys.argv,"directory",Path.cwd(),"pid",os.getpid())
    print("start",datetime.datetime.now(datetime.timezone.utc),len(tasks),flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        jobs=[pool.submit(run_item,args.base,args.scratch,args.out,args.kind,i) for i in tasks]
        for job in as_completed(jobs):
            print(json.dumps(job.result()),flush=True)
    print("all passed",datetime.datetime.now(datetime.timezone.utc),flush=True)


if __name__=="__main__":
    main()

