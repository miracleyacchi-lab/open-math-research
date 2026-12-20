"""Exact finite combinatorial check; does not assert a Lean-accepted GridSpan."""
import argparse, importlib.util, json
from pathlib import Path
pa=argparse.ArgumentParser();pa.add_argument('evidence',type=Path);a=pa.parse_args()
p=a.evidence
sp=importlib.util.spec_from_file_location('g29',p/'g29_25_47_75.py')
g=importlib.util.module_from_spec(sp);sp.loader.exec_module(g)
J=json.loads((p/'g29_25_47_75_light.json').read_text())
R=g.rows((74,)); ids=J['blocks']['74']['cols']; rows=[R[j] for j in ids]
own=list(g.labels[74]); nonowners=[i for i in range(g.R) if i not in own]
d,e=g.a-len(own),g.b-len(own); assert (d,e)==(16,38)
radial=[i for i,j,_ in rows if i==j];cross=[(i,j) for i,j,_ in rows if i!=j]
assert set(radial)==set(nonowners) and len(radial)==len(nonowners)==599
pos={i:(k,k) for k,i in enumerate([594,595,596,597,598,363,364])}
assert all(i in nonowners and j in nonowners for i,j in cross)
used=set(pos.values())|{(pos[i][0],pos[j][1]) for i,j in cross}
assert len(used)==len(pos)+len(cross)==16
rest=sorted(set((i,j) for i in range(d) for j in range(e))-used)
labels=sorted(set(nonowners)-set(pos))
assert len(rest)==len(labels)==592
pos.update(zip(labels,rest))
reduced=[(pos[i][0],pos[j][1]) for i,j,_ in rows]
assert set(reduced)==set((i,j) for i in range(d) for j in range(e)) and len(reduced)==608
# Own label p receives e_p in X and Y. Its two arm banks give units in
# all coordinates with row <9 or column <9. Repeated overlap is harmless.
arms={(i,j) for i in range(g.a) for j in range(g.b) if i<len(own) or j<len(own)}
lifted={(len(own)+i,len(own)+j) for i,j in reduced}
assert not arms&lifted and len(arms|lifted)==g.a*g.b
print(json.dumps(dict(owner=own,axis_shape=[d,e],selected_radials=len(radial),selected_cross=cross,
                    free_labels=len(labels),reduced_permutation=len(reduced),owned_arm_cells=len(arms),
                    literal_cells=len(arms|lifted),evidence='exact integer one-hot coordinates; Lean not checked'),indent=2))
