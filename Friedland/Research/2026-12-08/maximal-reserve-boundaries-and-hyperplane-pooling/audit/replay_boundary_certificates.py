"""Independent driver replay of pinned finite boundary certificates.

Reuses the certificate author's exact modular construction and elimination
functions. This is a full evidence replay, not an independent matrix engine.
It never rewrites the boundary author's files.
"""
import hashlib
import importlib.util
import json
import random
from pathlib import Path

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'boundary'
spec=importlib.util.spec_from_file_location('odd_boundary_certificates',BASE/'verify_all_odd_small_bases.py')
mod=importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
data=json.loads((BASE/'ALL_ODD_SMALL_BASE_CERTIFICATES.json').read_text())
prime=data['prime']
checked=0
for rec in data['records']:
    a=rec['a'];s=rec['s'];nodes=list(range(1,a+1));two=rec['two_indices']
    rng=random.Random(rec['seed'])
    for attempt in range(1,rec['attempt']+1):
        rows=mod.marked_rows(nodes,rec['k'],s-2,two,prime,rng)
    columns=mod.overflow_vectors(a,nodes,rec['c'],rec['cprime'],two,prime)
    matrix=mod.augmented(rows,nodes,columns,prime)
    pivots,det=mod.full_column_minor(matrix,prime)
    assert pivots==rec['minor_rows']
    assert det==rec['minor_determinant_mod_p'] and det!=0
    raw=json.dumps({'X':rows,'matrix':matrix},separators=(',',':')).encode()
    assert hashlib.sha256(raw).hexdigest()==rec['factor_and_matrix_sha256']
    checked+=1
out={
    'reviewer':'literature_and_audit','status':'PASS',
    'replayed_certificates':checked,'prime':prime,
    'certificate_sha256':hashlib.sha256((BASE/'ALL_ODD_SMALL_BASE_CERTIFICATES.json').read_bytes()).hexdigest(),
    'source_code_sha256':hashlib.sha256((BASE/'verify_all_odd_small_bases.py').read_bytes()).hexdigest(),
    'scope':'Full seed/row/minor/hash replay using the source exact construction functions; not an independent literal equation engine.'
}
(HERE/'BOUNDARY_REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
