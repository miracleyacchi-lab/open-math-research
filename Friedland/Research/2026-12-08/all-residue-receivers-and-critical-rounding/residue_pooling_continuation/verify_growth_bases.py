"""Twelve actual perfect growth bases for residue anchors.

First-factor dimension 3. The joint growth has B dimension 6 and nine
C-only pairs; the dummy growth has B dimension 3 and no C-only pairs.
Both have 3+s B-only pairs with a fixed independent/frame C pattern.
The complete matrix is square. Nonzero determinants are exact certificates.
"""
from pathlib import Path
from random import Random
import hashlib
import json
import numpy as np
from verify_pooling_bases import unit, tensor, rref, determinant_mod, digest

PRIMES = (1009,1013)

def config(s,c,kind='growth'):
    tau=3+s
    text=f"residue-anchor-{kind}-v1:20261208:{s}:{c}"
    seed=int.from_bytes(hashlib.sha256(text.encode()).digest()[:8],"big")
    rng=Random(seed)
    def vector(d): return [rng.randint(1,19) for _ in range(d)]
    zs=[unit(c,i) for i in range(min(tau,c))]
    if tau>c: zs.append([1]*c)
    assert len(zs)==tau and tau<=c+1
    b,p,E=(6,9,3*c-6-2*s) if kind=='growth' else (3,0,3*c-3-s)
    return {'s':s,'kind':kind,'dimensions':[3,b,c], 'seed_text':text,'seed_integer':str(seed),
            'resampling_attempts':0,
            'C_only_pairs':[{'A':vector(3),'B':vector(b)} for _ in range(p)],
            'B_only_pairs':[{'A':vector(3),'C':z} for z in zs],
            'A_only_probes':[{'B':vector(b),'C':vector(c)} for _ in range(E)]}

def raw(cfg):
    _,b,c=cfg['dimensions']
    rows=[]
    for p in cfg['C_only_pairs']:
        rows += [tensor(p['A'],p['B'],unit(c,k)) for k in range(c)]
    for p in cfg['B_only_pairs']:
        rows += [tensor(p['A'],unit(b,j),p['C']) for j in range(b)]
    base=len(rows)
    for p in cfg['A_only_probes']:
        rows += [tensor(unit(3,i),p['B'],p['C']) for i in range(3)]
    return rows,base

def main():
    out=Path(__file__).with_name('growth_results');out.mkdir(exist_ok=True)
    records=[]
    for kind in ('growth','dummy'):
      for s in (1,2):
        for c in range(s+2,s+5):
            cfg=config(s,c,kind); rows,base=raw(cfg)
            assert len(rows)==len(rows[0])==3*cfg['dimensions'][1]*c
            for prime in PRIMES:
                det=determinant_mod(rows,prime)
                pivots=rref(np.array(rows,dtype=np.int64).T,prime)[1]
                base_rank=len(rref(rows[:base],prime)[1])
                result={'configuration':cfg,'prime':prime,'actual_matrix_shape':[len(rows),len(rows)],
                        'base_columns':base,'base_rank':base_rank,
                        'full_rank':len(pivots),'determinant_mod_prime':det,
                        'integer_vectors_sha256':digest(rows),
                        'status':'PASS' if det and base_rank==base else 'RANK_DROP',
                        'prefix_reason':'A nonzero full square determinant makes all its columns independent, hence every whole-probe prefix has the exact rank.'}
                filename=f's{s}_c{c}_{kind}_mod_{prime}.json'
                (out/filename).write_text(json.dumps(result,indent=2)+'\n')
                summary={k:result[k] for k in ('prime','base_rank','full_rank','determinant_mod_prime','status')}
                summary.update({'s':s,'c':c,'kind':kind,'result_file':filename})
                records.append(summary);print(json.dumps(summary),flush=True)
    report={'status':'PASS' if all(x['status']=='PASS' for x in records) else 'OBSERVED_FAILURE',
            'records':records,'fixed_shapes':12,'resampling_attempts':0}
    (out/'VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
    return 0 if report['status']=='PASS' else 1

if __name__=='__main__': raise SystemExit(main())
