from pathlib import Path as P
s=P(__file__).with_name('find-one-actual-common-696-mark-list-and-the-original-seven-supported-rows.py').read_text().replace('p=1009; seed=202612270116','p=1009; seed=202612270120')
a=s.index('x=rng.integers(');b=s.index('flat=U.reshape',a)
s=s[:a]+'''# 622 true tail marks are literal unit basis pairs, hence their genuine point
# equations simply set those 622 cells to zero, with no determinant receipt.
cells=sorted([14*j+int(i) for j in range(55) for i in rng.choice(14,3 if j<38 else 2,replace=False)])
tail=np.array(sorted(set(range(770))-set(cells)));cells=np.array(cells)
assert len(tail)==622 and len(cells)==148
x=np.zeros((696,14),dtype=np.int64);y=np.zeros((696,55),dtype=np.int64)
x[:74]=rng.integers(1,p,(74,14),dtype=np.int64);y[:74]=rng.integers(1,p,(74,55),dtype=np.int64)
for l,c0 in enumerate(tail):x[74+l,c0%14]=1;y[74+l,c0//14]=1
evalM=(y[:,:,None]*x[:,None,:]%p).reshape(n,a*b)
small=evalM[:74,cells]
k0,N,pivot,steps=rref_kernel(small);assert k0==74 and N.shape==(148,74)
U=np.zeros((770,74),dtype=np.int64);U[cells]=N
assert not (evalM@U%p).any();stamp('622 actual unit-pair tail marks disappear directly; true remaining 74x148 evaluation rank74, full696/kernel74')
'''+s[b:]
s=s.replace("data={'x':x","data={'activeCells':cells,'deadUnitCells':tail,'actual74x148':small,'active148kernel74':Nsave,'x':x").replace("flat=U.reshape","Nsave=U[cells].copy();flat=U.reshape")
s=s.replace("assert k==74 and N.shape==(77,3) and not (T@N%p).any()","\n if k!=74:stamp(('sparse tail rejected: actual sender rank',idx,k));sys.exit(2)\n assert N.shape==(77,3) and not (T@N%p).any()")
s=s.replace("assert k==70 and N.shape==(74,4) and not (N.T@T%p).any()","\n if k!=70:stamp(('sparse tail rejected: actual receiver rank',idx,k));sys.exit(2)\n assert N.shape==(74,4) and not (N.T@T%p).any()")
exec(compile(s,__file__,'exec'))
