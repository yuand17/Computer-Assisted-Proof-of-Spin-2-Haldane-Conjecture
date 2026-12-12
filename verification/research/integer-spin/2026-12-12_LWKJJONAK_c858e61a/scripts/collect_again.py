"""Repeat the original collect() in a new dir, using only fresh measurements.
Run in an unmodified December 12 source tree in a complete checkout:
  python -B collect_again.py REGEN REFINED NEW_DIR
REGEN is the --out tree of rebuild.py, REFINED contains the two independently
remeasured D988 JSON records. Every physical sign threshold is unchanged.
"""
from pathlib import Path
import json,os,sys,shutil,subprocess
from hashlib import sha256
assert __debug__
root=Path.cwd().resolve()
sys.path.insert(0,str(root/'replay'))
import rebuild
run,extra,out=(Path(s).resolve() for s in sys.argv[1:])
assert root==rebuild.ROOT
log=run/'logs'
expected={'intdot','arithmetic','aux','eight','seed','short','ladders','geometry','cone','absolute','tiles','shuffle'}
expected.update(f'{part}{i}' for part in ['ex','ob','propose','measure'] for i in range(6))
for tag in sorted(expected):
    info=json.loads((log/(tag+'.json')).read_bytes())
    raw=(log/(tag+'.log')).read_bytes()
    assert info['status']==0 and sha256(raw).hexdigest()==info['sha256'],tag
print('Fresh generation logs accepted:',len(expected))
os.umask(0o077)
out.mkdir(parents=True,exist_ok=False)
(out/'logs').mkdir()
for item in ['aux','short','eight','seed']:
    shutil.copyfile(log/(item+'.log'),out/'logs'/(item+'.log'))
for name in rebuild.inputs:
    dest=out/name
    dest.parent.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(root.parent/name,dest)
original=run/root.name
here=out/root.name
for part in ['ex','ob']:
    for i in range(6):
        name=f'workers/energy/{part}{i}.json'
        shutil.copyfile(original/name,here/name)
records=Path('workers/relay2/records')
(here/records).mkdir()
changed={'s0e1.json','s1e-1.json'}
assert {p.name for p in extra.glob('s*e*.json')}==changed
allblocks=list((original/records).glob('s*e*.json'))
assert len(allblocks)==37
for f in allblocks:
    use=extra/f.name if f.name in changed else f
    a=json.loads(use.read_bytes())
    assert a['sources']==json.loads(f.read_bytes())['sources']
    if use!=f:
        old=json.loads(f.read_bytes())
        print(f.name,'Gram',old['gram'],'->',a['gram'],'residual',old['res'],'->',a['res'])
    shutil.copyfile(use,here/records/f.name)
env=dict(os.environ,USE_SIGNED_SIMD="1",PYTHONPATH="",PYTHONOPTIMIZE="",PYTHONDONTWRITEBYTECODE="1")
rebuild.Runner(here,env).collect()
print('PASS unmodified collect with the ordinary bounds and new proposals')
