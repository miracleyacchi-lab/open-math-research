"""One explicit correction of a documented coincident C line.

The initial last probe C=(15,15,15,15) is proportional to the last
B-only pair C=(1,1,1,1). Their three-dimensional arm spaces intersect
in one actual tensor, making the perfect square matrix singular.
Change just the first coordinate 15 to 16. No random calls or retry loop.
"""
from pathlib import Path
import copy
import json
import numpy as np
from verify_pooling_bases import rref, determinant_mod, digest
from verify_growth_bases import raw

def main():
    root=Path(__file__).parent
    source=root/'growth_results/s2_c4_dummy_mod_1009.json'
    original=json.loads(source.read_text())
    cfg=copy.deepcopy(original['configuration'])
    assert cfg['A_only_probes'][-1]['C']==[15,15,15,15]
    assert cfg['B_only_pairs'][-1]['C']==[1,1,1,1]
    cfg['A_only_probes'][-1]['C'][0]=16
    cfg['explicit_correction']={'original_last_probe_C':[15,15,15,15],
        'corrected_last_probe_C':[16,15,15,15],
        'reason':'The original probe and the last B-only pair have the same C line; their arm spaces share x_last tensor y_probe tensor z_last, forcing a nontrivial column dependence.'}
    rows,base=raw(cfg)
    out=root/'growth_repairs';out.mkdir(exist_ok=True)
    records=[]
    for prime in (1009,1013):
        det=determinant_mod(rows,prime)
        rank=len(rref(np.array(rows,dtype=np.int64).T,prime)[1])
        base_rank=len(rref(rows[:base],prime)[1])
        result={'configuration':cfg,'prime':prime,'actual_matrix_shape':[36,36],
            'base_columns':base,'base_rank':base_rank,'full_rank':rank,
            'determinant_mod_prime':det,'integer_vectors_sha256':digest(rows),
            'status':'PASS' if det and rank==36 and base_rank==base else 'RANK_DROP',
            'random_calls_in_correction':0,'original_failure_retained':True}
        name=f's2_c4_dummy_corrected_mod_{prime}.json'
        (out/name).write_text(json.dumps(result,indent=2)+'\n')
        record={'prime':prime,'rank':rank,'determinant_mod_prime':det,'status':result['status'],'file':name}
        records.append(record);print(json.dumps(record),flush=True)
    report={'records':records,'status':'PASS' if all(x['status']=='PASS' for x in records) else 'OBSERVED_FAILURE'}
    (out/'VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
    return 0 if report['status']=='PASS' else 1

if __name__=='__main__':raise SystemExit(main())
