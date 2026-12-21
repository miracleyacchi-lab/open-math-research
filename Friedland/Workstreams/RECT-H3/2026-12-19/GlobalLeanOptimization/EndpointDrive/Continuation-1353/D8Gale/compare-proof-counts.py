"""Static scalar-output comparison; not a Lean speed estimate."""
from pathlib import Path
import json
old=Path('h3-publish-1248/Replay/D8FixedTrace/SHAPE-COUNTS.json')
d=json.loads(old.read_text()); old_blocks=[d[k] for k in ('pairs','slice','window')]
def span_check(m,f): return {"square_outputs":m*m,"kernel_relation_outputs":m*f}
cases={"same_pair_pivot":(1,437,57),"same_57_mark_kernels":(57,49,8),
       "large_square_minor":(1,456,0),"small_square_minor":(1,112,0)}
new={r:{"certificate_count":s,**{k:s*v for k,v in span_check(m,f).items()}}
     for r,(s,m,f) in cases.items()}
oldSq=sum(x['separate_square_selected_products'] for x in old_blocks)
oldRel=sum(x['selected_relation'] for x in old_blocks)
newSq=sum(x['square_outputs'] for x in new.values())
newRel=sum(x['kernel_relation_outputs'] for x in new.values())
print(json.dumps({"status":"conditional ledger if finite-to-complex chart and reusable local gluing are established; no runtime inference",
"old":{"blocks":sum(x['count'] for x in old_blocks),"square_outputs":oldSq,"kernel_relation_outputs":oldRel},
"new_nested_reps":new,"new_total":{"blocks":sum(x['certificate_count'] for x in new.values()),"square_outputs":newSq,"kernel_relation_outputs":newRel},
"savings":{"square_outputs":oldSq-newSq,"kernel_relation_outputs":oldRel-newRel},
"unpriced":"physical coefficient generation/readback, integral/rational chart and nonzero-determinant transports, separate type checks and object sizes, common-open proof, official composition"},indent=2))
