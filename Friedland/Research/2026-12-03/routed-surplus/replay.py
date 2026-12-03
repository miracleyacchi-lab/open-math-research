"""Rebuild each literal matrix from saved integer factors, without resampling."""
from pathlib import Path
import numpy as np
from verify import literal_jac
for f in sorted(Path(__file__).resolve().parent.glob('witness_*.npz')):
    data=np.load(f,allow_pickle=False);X,Y,Z,p=data['X'],data['Y'],data['Z'],int(data['p'])
    assert len(X)==len(Y)==len(Z)
    goal=X.shape[1]*Y.shape[1]*Z.shape[1]
    got=literal_jac(X,Y,Z,p)
    print(f.name,'rank',got,'target',goal,flush=True)
    assert got==goal
print('REPLAY_COMPLETE',flush=True)
