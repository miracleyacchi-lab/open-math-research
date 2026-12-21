"""Make a conservative, receipt-bound work inventory; does not run Lean."""
from pathlib import Path
from csv import DictReader
from math import ceil
import hashlib, sys
root=Path('h3-g29-rehydrate')
frozen=Path('h3-publish-1312/G29')
seal=Path(sys.argv[1]) if len(sys.argv)>1 else frozen/'20261221T042545Z-22sealed'
N=int(sys.argv[2]) if len(sys.argv)>2 else 680
a=(seal/'ACCEPTANCE.tsv').read_text()
for name in (f'G29Temporal01LActual{N}Joined',f'G29Small01LeftPolyPrefix{N}'):
    assert any(name in x.split("\t")[:2] for x in a.splitlines())
    stamp=(seal/'payload/log'/(name+'.accepted')).read_text().split()
    assert stamp[1]=='strict-independent'
rows=list(DictReader((frozen/'RESIDUAL-INPUTS.tsv').open(),delimiter='\t'))
print('bank\tn\t2n\tphysical_prefix_credited\topen_observations_under_old_route\tceil32_if_startable\tanchor_class')
for r in rows:
    name=r['anchor_module']
    assert hashlib.sha256((root/'arithmetic-input'/(name+'.lean')).read_bytes()).hexdigest()==r['anchor_sha256']
    accepted=N if r['residue']=='010' else 0
    rest=int(r['required_moments'])-accepted
    anchor='actual join + Padé prefix at '+seal.name if accepted else 'pinned numeric source; no same-physical/Padé joined receipt located'
    print(r['residue'],r['n'],r['required_moments'],accepted,rest,ceil(rest/32),anchor,sep='\t')
