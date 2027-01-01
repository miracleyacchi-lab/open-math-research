"""Rebuild all accepted inputs in an empty directory and compare the submitted hashes."""
from pathlib import Path
import hashlib, json, subprocess, sys, tempfile
base = Path(__file__).resolve().parent
rows = json.loads((base/'validation/map.json').read_text())
assert len({r['k'] for r in rows}) == len({r['path'] for r in rows}) == len(rows) == 35
order = ['variant.py','column.py','walk.py']
with tempfile.TemporaryDirectory() as td:
    for step in ['repair.py'] + order:
        keys = [r['k'] for r in rows if step == 'repair.py' or
                (r.get('variant') and order.index(r['variant']) >= order.index(step))]
        if keys:
            subprocess.run([sys.executable, str(base/step), *keys],cwd=td,check=True)
    for r in rows:
        b = (Path(td)/r['path']).read_bytes()
        assert len(b) == r['n'] and hashlib.sha256(b).hexdigest() == r['h'], r['k']
        v = json.loads((base/'validation'/(r['k']+'.json')).read_text())
        assert r['submitted'] and v['file'] == r['path'] and v['ok'] and v['verdict'] == 'accepted'
    print('35 source hashes and saved verdicts matched. This does not rerun Lean.')
