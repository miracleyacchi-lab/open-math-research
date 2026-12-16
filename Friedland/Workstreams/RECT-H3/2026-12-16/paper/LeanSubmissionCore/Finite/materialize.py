from pathlib import Path
import json,hashlib
from fast_render import generate as fast
from quotient_render import generate as quot
m={f:h for l in Path('SHA256SUMS').read_text().splitlines() for h,f in [l.split('  ')]}
for t,a,b,c in json.loads(Path('certificates.json').read_text()):
    f=Path(f'{t}GF2Data{a}_{b}_{c}.lean')
    if not f.exists():
        if t=='Fast':fast(a,b,c)
        else:quot(a,b,c,reduced=t=='Red')
    assert hashlib.sha256(f.read_bytes()).hexdigest()==m[f.name]
print('PASS exact data reconstructed')
