"""Collect fresh alternative measurements. Check complete label sets, positivity
guards, identifiers and overlaps with a *separate* reference measurement.
An old enclosure never tightens an input in the independent calculation.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import tarfile
import math

if not __debug__:
    raise RuntimeError("Enable assertions")
ID="2026-12-12_yuand17_2236626c"
HERE=Path(__file__).resolve().parent


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def overlap(o,a):
    x,e=map(Q,o)
    y,h=map(Q,a)
    return e>=0 and h>=0 and abs(x-y)<=e+h


def flat(a):
    return [v for row in a for v in row] if a and isinstance(a[0],list) else a


def process(gram,mid,waves,out,scratch,ref=None):
    root=None if not ref else ref/ID/"workers"
    a=read(gram/"blocks988.json")["blocks"]
    b=read(gram/"blocks1573.json")["blocks"]
    assert len(a)==37 and sum((2*int(k.split(":")[0])+1)*v["d"] for k,v in a.items())==988**2
    assert len(b)==42 and sum((2*v["J"]+1)*v["n"] for v in b.values())==1573**2
    assert sum(v["n"]>0 for v in b.values())==41
    assert max(Q(v.get("full_operator_bound",2)) for v in a.values())<Q("1.011")
    assert max(Q(v.get("q",0)) for v in b.values())<Q(".845")
    print("D988 upper on full T",float(max(Q(v["full_operator_bound"]) for v in a.values())))
    print("D1573 max q",float(max(Q(v.get("q",0)) for v in b.values())))
    print("D1573 weighted sum of squared Frobenius norms <=",float(sum(
          (2*v["J"]+1)*Q(v.get("transfer_fn",0))**2 for v in b.values())))
    print("peak GPU array allocation",max(v.get("measured_gpu_alloc_bytes",0) for v in b.values()))
    out.mkdir(exist_ok=False)
    folder=out/"middle"
    folder.mkdir()
    checks=0
    entries=0
    for k,v in sorted(a.items()):
        s,e=map(int,k.split(":"))
        tag=f"s{s}e{e}"
        detail=read(mid/(tag+".json"))
        assert detail["v"]==[s,e] and detail["r"]==v["r"] and detail["d"]==v["d"]
        assert v["proposal"]==detail["proposal"]==digest(scratch/"relay"/(tag+".npz"))
        assert all(err*1000<1<<50 for err in v["ll"])
        detail.update(v)
        if root:
            old=read(root/"relay2/records"/(tag+".json"))
            assert old["proposal"]==detail["proposal"]
            assert old.get("lambda",[])==detail.get("lambda",[])
            for key in ["H","M","V","W","C"]:
                if not detail.get(key):
                    assert not old.get(key)
                    continue
                xs=flat(detail[key])
                ys=flat(old[key])
                distance2=sum((x-y)**2 for x,y in zip(xs,ys,strict=True))
                err=detail[key+"_e"]+old[key+"_e"]
                assert distance2<=err**2,(k,key,math.sqrt(distance2),err)
                checks+=1
                entries+=len(xs)
        (folder/(tag+".json")).write_text(json.dumps(detail,sort_keys=True)+"\n")
    print("D988 overlapping Frobenius balls and entries",checks,entries)
    for k,v in b.items():
        if v["k"]:
            p=scratch/"energy"/f'ordinary_s{v["J"]}_e{v["parity"]}.npz'
            assert v["proposal"]==digest(p)
    (out/"blocks.json").write_text(json.dumps({"blocks":b},sort_keys=True,indent=1)+"\n")
    responses={}
    old=read(root/"energy/integer4.json") if root else {}
    match=0
    diff=[]
    for wave in waves:
        for f in sorted(wave.glob("*.json")):
            data=read(f)
            k=data["label"]
            tag=k.replace(":","_")
            assert k not in responses and f.stem==tag
            assert data["complete"] and data["all_pairs"]
            p=scratch/"energy"/("response_p2_"+tag+".npz")
            assert data["proposal_sha256"]==digest(p)
            values=data["values"]["pairs"]
            assert len(values)==51
            if root:
                v=old[k]["values"]["pairs"]
                for pair,w in values.items():
                    if pair in v:
                        if not overlap(v[pair],w):
                            diff.append((k,pair,v[pair],w))
                        else:
                            match+=1
            responses[k]=data
    assert len(responses)==38 and sum(a["large"] for a in responses.values())==13
    assert not root or set(responses)==set(old)
    print("D1573 measured pairings",sum(len(a["values"]["pairs"]) for a in responses.values()),
          "shared and overlapping",match,"disjoint",len(diff))
    assert not diff,diff[:2]
    (out/"responses.json").write_text(json.dumps(responses,sort_keys=True,indent=1)+"\n")
    print("PASS new data collection",out)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    parser.add_argument("scratch",type=Path)
    parser.add_argument("waves",nargs="+",type=Path)
    parser.add_argument("--gram",type=Path,default=Path("gram"))
    parser.add_argument("--middle",type=Path,default=Path("mid"))
    parser.add_argument("--ref",type=Path)
    parser.add_argument("--pack",action="store_true")
    args=parser.parse_args()
    process(args.gram,args.middle,args.waves,args.out,args.scratch,args.ref)
    if args.pack:
        with tarfile.open("new-matrices.tar.gz","x:gz") as z:
            for src in [args.gram,args.middle,*args.waves]:
                assert int(Path(str(src)+".exit").read_text())==0
                z.add(Path(str(src)+".log"))
                z.add(Path(str(src)+".exit"))
                for path in sorted(src.glob("*.log")):
                    z.add(path)
                for path in sorted(src.glob("*.json")):
                    if src==args.gram and not path.name.startswith("blocks"):
                        continue
                    z.add(path)
        print("new-matrices.tar.gz",digest(Path("new-matrices.tar.gz")))

