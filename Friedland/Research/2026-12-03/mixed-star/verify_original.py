"""Check saved literal factors using the original, unreduced tangent matrix."""
import numpy as np
from pathlib import Path
from base import literal
for f in sorted(Path(__file__).parent.glob('literal_*.npz')):
    d=np.load(f);X,Y,Z,p=[d[k] for k in ('X','Y','Z','p')];p=int(p)
    N=X.shape[1]*Y.shape[1]*Z.shape[1];got=literal(X,Y,Z,p)
    assert got==N
    print('ORIGINAL_J',f.name,p,got,'of',N,flush=True)
