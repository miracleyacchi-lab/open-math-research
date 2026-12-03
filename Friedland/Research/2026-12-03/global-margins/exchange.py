"""Strict basis-exchange certificate. Floating LP is only a search.
Every rational exchange is enumerated exactly with SymPy; rounded integer
weights are checked exactly. No rank assertion follows from LP infeasibility.
"""
import numpy as np, sympy as sp, math, json
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from pathlib import Path
from verify import incidence, partition, rows_for, determinant, margins, sign_order

def cert(shape,bins,rows):
    E,D=incidence(shape);N=len(E);a,b,c=shape;d=a+b+c;r=len(bins);idx=np.array(E)+np.array([0,a,a+b]);arcs=[]
    for g,(B,R) in enumerate(zip(bins,rows)):
        A=sp.Matrix(D[np.ix_(R,B)].tolist());L=A.inv()*sp.Matrix(D[R,:].tolist());outside=set(range(N))-set(B)
        for e in outside:
            for i,f in enumerate(B):
                if L[i,e]!=0:arcs.append((g,f,e))
    m=lil_matrix((len(arcs),r*d+N),dtype=np.int64)
    for k,(g,f,e) in enumerate(arcs):
        for x in idx[e]:m[k,g*d+int(x)]-=1
        for x in idx[f]:m[k,g*d+int(x)]+=1
        m[k,r*d+e]-=1;m[k,r*d+f]+=1
    m=m.tocsr();res=linprog(np.zeros(r*d+N),A_ub=m,b_ub=-np.ones(len(arcs)),bounds=(None,None),method='highs',options={'time_limit':2})
    if not res.success:return None
    w=np.rint(20*res.x).astype(np.int64)
    if not np.all(m@w<=-1):return None
    return {'shape':shape,'bins':bins,'rows':rows,'weights':w.tolist(),'arcs':len(arcs),'coefficient':sign_order(sum(bins,[]))*int(np.prod([determinant(D[np.ix_(R,B)]) for R,B in zip(rows,bins)],dtype=object))}

if __name__=='__main__':
    data=[]
    for shape in [(2,2,2),(2,2,3),(3,3,3),(3,3,4),(4,4,4),(4,4,6)]:
        E,D=incidence(shape);r=math.ceil(len(E)/len(D));success=0
        for seed in range(8):
            bins=partition(D,r,seed);rows=rows_for(D,bins);q=cert(shape,bins,rows)
            if q:success+=1;data.append(q);break
        print('EXCHANGE',shape,'attempts',seed+1,'strict_certificate',success,flush=True)
    Path(__file__).with_name('exchange_witnesses.json').write_text(json.dumps(data,indent=1))
