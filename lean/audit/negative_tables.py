"""Exercise sign, linkage and parsing checks using temporary, mutated copies."""
from pathlib import Path
import re, subprocess, sys, tempfile
folder = Path('Haldane/Certificates')
src = Path(sys.argv[1])/folder/'Case1.lean'
data = src.read_text(encoding='utf-8')
tests = [
    ('cap for the first branch below exp(-z)', data.replace('68769761039063 ', '1 ')),
    ('terminal rank inconsistent with the last block',
        data.replace('def finish : Point := ⟨15016,', 'def finish : Point := ⟨15018,', 1)),
    ('insufficient cutoff at the last wide interval',
        data.replace('70608389159917, 1629311918206,', '70608389159917, 1,', 1)),
    ('unattainable cross bound at the first step',
        data.replace('250360635972751, 529494175635016,','999999999999999, 529494175635016,',1)),
]
with tempfile.TemporaryDirectory() as tmp:
    target = Path(tmp)/folder/src.name
    target.parent.mkdir(parents=True,exist_ok=True)
    for why, bad in tests:
        assert bad != data
        target.write_text(bad,encoding='utf-8')
        p = subprocess.run([sys.executable, '-B', Path(__file__).with_name('check_tables.py'), tmp],
                           text=True,capture_output=True)
        assert p.returncode != 0 and 'AssertionError' in p.stderr, p
        print("Rejected:",why,"|",p.stderr.splitlines()[-2].strip())
