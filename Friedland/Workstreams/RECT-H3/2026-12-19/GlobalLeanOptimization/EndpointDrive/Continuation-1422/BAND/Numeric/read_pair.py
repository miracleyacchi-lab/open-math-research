from pathlib import Path
import json,re,sys
from hashlib import sha256
from time import perf_counter
import numpy as np
R,J,N=map(Path,sys.argv[1:4]); t=perf_counter()
d=json.loads(J.read_bytes()); f=np.load(N)
A=f['original_pair']; h=sha256(A[:,:135].astype('<u2').tobytes()).hexdigest()
assert h==d['A_sha256_u16le']
for i,p in enumerate(d['source_rows']):
 raw=(R/p['source']).read_bytes()
 assert sha256(raw).hexdigest()==p['source_sha256']
 row=list(map(int,re.search(rb'def pairPilotRow'+str(i).encode()+rb'\s*:\s*Array Nat\s*:=\s*#\[([0-9,\s]+)\]',raw)[1].split(b',')))
 assert np.array_equal(A[i],row)
print(json.dumps(dict(candidate_input_sha256=sha256(J.read_bytes()).hexdigest(),pivot_sha256=h,
 all_135_physical_source_rows_match=True,columns=169,new_rank_replayed=False,numeric_only=True,
 seconds=perf_counter()-t),indent=2))
