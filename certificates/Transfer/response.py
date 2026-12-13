"""Re-measure D1573 response columns without the earlier physical MPO tables."""
from engine import *
import argparse
import time
import resource
import os


def scalar(x,y):
    a,e = x.pairing(y)
    assert a.shape==(1,1)
    return Q(a.item(),U),e


def positive_norm(x):
    return up(x.norm+x.e)


def high_pair(engine,s,L,R,cache_left,cache_right,ell,k):
    def half(cache,seed,word,adj):
        if not word:
            return seed
        if word not in cache:
            cache[word]=engine.op(half(cache,seed,word[:-1],adj),word[-1],adj)
        return cache[word]
    tot=Q(0)
    err=Q(0)
    for path,w in recipes(True,s,ell,k):
        split=len(path)//2
        a=half(cache_left,L,path[:split],True)
        b=half(cache_right,R,path[split:][::-1],False)
        m,d=scalar(a,b)
        tot+=Q(w,U)*m
        err+=Q(abs(w),U)*d
    err+=Q(1<<23,U)*(1+positive_norm(L))*(1+positive_norm(R))
    return tot,up(err)


def one(engine,base,scratch,label,detail=True,all_pairs=False):
    start = time.perf_counter()
    def log(*args):
        print(label,*args,"sec",round(time.perf_counter()-start,2),
              "KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    folder=base/ROOT/"workers/energy"
    header=read(folder/"frozen_heads.json")
    prior={**header["nominal"],**read(folder/"frozen_low.json")}
    s,e,index=map(int,label.split(":"))
    outer=abs(Q(header["locations"][label]["center"]))>Q(".915")
    path=scratch/"energy"/f"response_p2_{s}_{e}_{index}.npz"
    with np.load(path,allow_pickle=False) as p:
        assert str(p["label"])==label
        z=p["coords"]
    assert z.dtype==np.int64 and z.shape==(2,12,engine.dims[s,e])
    raw=z[0].astype(object)+(z[1].astype(object)<<63)
    def v(i,j):
        return engine.expand(s,e,Mat(limbs((raw[i]+raw[j])[:,None])))
    L=[v(1,3),v(4,5),v(6,7)]
    R=[v(0,2),v(8,9),v(10,11)]
    TL=[engine.T(s,x,True) for x in L]
    TR=[engine.T(s,x) for x in R]
    a=scalar(L[0],TR[0])[0]/scalar(L[0],R[0])[0]
    b,c=map(lambda x:Q(x[0]),prior[label][1:3])
    obs={"a":[a,b,c]}
    def side(cols,ts,adj,key):
        # Q_{11}, Q_{12}, Q_{22} are already divided by k!.
        actions={}
        for i,j in [(1,1),(1,2),(2,2)]:
            name=str(i)+str(j)
            actions[name]=[engine.contract(s,i,j,x,adj) for x in cols[:3-j]]
        x,u,v=cols
        B,D=actions["11"]
        H=actions["12"][0]
        W=actions["22"][0]
        defects=[
            [(1,ts[0]),(-a,x)],
            [(1,ts[1]),(-a,u),(-b,x),(1/a,B)],
            [(1,ts[2]),(-a,v),(-b,u),(-c,x),(1/a,D),(-b/a**2,B),(1/a,H),(1/a**2,W)]]
        res=[positive_norm(linear(d)) for d in defects]
        obs[key]={"res":res,"norms":[positive_norm(x) for x in cols]}
        log(key,[float(d) for d in res])
        assert res[0]<Q("1e-12") and max(res)<Q("1e-8")
        return actions
    left=side(L,TL,True,"left")
    right=side(R,TR,False,"right")
    pairs={}
    for i,j in product(range(3),repeat=2):
        prefix=f"{i}{j}:"
        pairs[prefix+"I"]=scalar(L[i],R[j])
        pairs[prefix+"T"]=scalar(L[i],TR[j])
        for key in right:
            if i+j+int(key[1])>4:
                continue
            if j<len(right[key]):
                pairs[prefix+key]=scalar(L[i],right[key][j])
            elif i<len(left[key]):
                pairs[prefix+key]=scalar(left[key][i],R[j])
    if detail and (outer or all_pairs):
        for i,j in [(0,0),(0,1),(1,0),(1,1)]:
            cl={};cr={}
            for k in range(1,5-i-j):
                for l in range(1,k+1):
                    name=f"{i}{j}:{l}{k}"
                    if name not in pairs:
                        pairs[name]=high_pair(engine,s,L[i],R[j],cl,cr,l,k)
            log("all pairings",i,j,len(cl),len(cr))
    obs["pairs"]=pairs
    log("pair count",len(pairs))
    return {"values":obs,"proposal_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
            "label":label,"complete":detail,"all_pairs":all_pairs,"large":outer}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base',type=Path)
    parser.add_argument('scratch',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('labels',nargs="+")
    parser.add_argument('--all-pairs',action='store_true')
    args=parser.parse_args()
    engine=Engine(args.base,1573)
    for label in args.labels:
        dest=args.out/(label.replace(":","_")+".json")
        assert not dest.exists()
        obj=one(engine,args.base,args.scratch,label,all_pairs=args.all_pairs)
        with dest.open('x') as f:
            json.dump(obj,f,default=str,indent=1)
        print("saved",dest,flush=True)


if __name__=="__main__":
    main()

