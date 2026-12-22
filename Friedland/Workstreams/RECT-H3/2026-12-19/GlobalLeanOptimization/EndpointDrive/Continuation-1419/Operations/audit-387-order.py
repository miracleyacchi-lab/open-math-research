#!/usr/bin/env python3
"""Read-only preflight of the *original* 387 numerical aggregate.
Does not authorize a build or infer transitive closure from matching leaf names."""
import argparse,collections,hashlib,re
from pathlib import Path as P
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("--search",type=P,default=P("."),help="workspace of actual objects")
a=ap.parse_args();r=a.search.resolve();meta=P(__file__).resolve().parent.parent
p=meta/'OfficialReplay/Recovery/ORIGINAL-387-LEAF-PINS.tsv'
pins={l.split('\t')[0]:l.split('\t')[1] for l in p.read_text().splitlines()[1:]}
seen=collections.defaultdict(list)
for f in r.rglob('ThirdAlloc*.olean'):
 if f.stem in pins:seen[f.stem].append(f)
for name in ('ThirdFiniteAllocationGridResidualNext','ThirdHistoricalNegative387Next','ThirdHistoricalNegative387RestoredClosed','ThirdOfficialAfterRestored387Ends','ThirdFiniteOverlapRecovered'):
 seen[name].extend(r.rglob(name+'.olean'))
print('module\tstatus\texpected_olean_sha256\tobserved_exact_count\tother_variant_count')
for k,h in pins.items():
 exact=set();var=set()
 for o in set(seen[k]):
  d=hashlib.sha256(o.read_bytes()).hexdigest()
  (exact if d==h else var).add(d)
 print(k,'hash-identical-bytes' if exact else ('variant-only' if var else 'missing'),h,len(exact),len(var),sep='\t')
