"""Quick exact support-only screen for a smaller determinant certificate.
No replay of accepted moments, and no modular rank or probabilistic inference.
"""
from pathlib import Path
import sys,json
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching, connected_components
for path in sorted(Path(sys.argv[1]).glob('split_*.json')):
    d=json.loads(path.read_text())
    n=d['n']
    row,col=zip(*((i,j) for i,rr in enumerate(d['rows']) for j,w in rr if w%1009))
    A=csr_matrix((np.ones(len(row),dtype=np.int8),(row,col)),shape=(n,n))
    p=maximum_bipartite_matching(A,perm_type='column')
    assert sorted(p.tolist())==list(range(n))
    # Diagonal matching converts admissible permutation terms to SCCs.
    ncomp,label=connected_components(A[:,p],directed=True,connection='strong')
    sizes=sorted(map(int,np.bincount(label)),reverse=True)
    print(path.name,'n',n,'SCC',ncomp,'largest',sizes[:8])
