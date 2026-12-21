import pathlib,sys,hashlib
import numpy as np
base=pathlib.Path(sys.argv[1]); path=pathlib.Path(__file__).parent
for f,h in [('gale-actual-reuse-cert.npz','094b486810b10d94db109098e29d8443bda0f07397ef6cca0aa7ee96d807593a'),('gale-nested-small-cert.npz','8aba771a275479e0e9c214a7b20b48639a680e50639bc02f21a130d29b08e730')]:
 assert hashlib.sha256((base/f).read_bytes()).hexdigest()==h
d=np.load(base/'gale-actual-reuse-cert.npz'); sm=np.load(base/'gale-nested-small-cert.npz')
U=np.pad(sm['inverse'][1:5],((0,0),(0,2))).astype(np.int64).reshape(4,2,57)
L=np.array([[1,0,464,375,992,481,800,128,378,224,144,567,142,391],
            [0,1,692,798,564,610,297,869,186,738,89,607,253,290]])
Q=[]
def pack(a,n): return hex(sum(int(x)<<(i*n) for i,x in enumerate(a)))
def arr(a): return '#['+','.join(a)+']'
for i,u in enumerate(U,1):
 q=[]
 for t in range(14):
  h=d[f'local_basis8_{t}'].astype(np.int64); p=((L[:,t]@u)%1009)@h
  assert (p%1009).tolist()==[int(t*8+j==i) for j in range(8)]
  assert max(p//1009)<2**17
  q.append(pack(p//1009,17))
 Q.append(arr(q))
s=(path/'D8SmallRelationFactoredRow1422.template').read_text()
repl={
 'betaR1422':'betaBlock1422',
 'paddedSmallU1422 (r : Fin 2)':'paddedSmallUBlock1422 (row : Fin 4) (r : Fin 2)',
 '((@U@ >>>':'((((@U@ : Array Nat)[row.val]!) >>>',
 'private def weightsR (t':'private def weightsR (row : Fin 4) (t',
 'paddedSmallU1422 0':'paddedSmallUBlock1422 row 0',
 'paddedSmallU1422 1':'paddedSmallUBlock1422 row 1',
 'private def rr (t':'private def rr (row : Fin 4) (t',
 '(finSumFinEquiv t).val=0 ∧ k=0':'8*(finSumFinEquiv t).val+k.val=row.val+1',
 'quotWords : Array Nat':'quotWords : Array (Array Nat)',
 'private def qr (t':'private def qr (row : Fin 4) (t',
 'quotWords[(finSumFinEquiv t).val]!':'(quotWords[row.val]!)[(finSumFinEquiv t).val]!',
 '∀ t : I2, (∑ e : Fin 57, weightsR t':'∀ (row : Fin 4) (t : I2), (∑ e : Fin 57, weightsR row t',
 '(rr t)':'(rr row t)',
 '(qr t)':'(qr row t)',
 'private theorem hR (t':'private theorem hR (row : Fin 4) (t',
 '(weightsR t':'(weightsR row t',
 '(rr t k':'(rr row t k',
 'qr t j <':'qr row t j <',
 'packedR t':'packedR row t',
 'private theorem cast_weightsR (t':'private theorem cast_weightsR (row : Fin 4) (t',
 'theorem small_relation_padded_first_inverse_row1422 (t':'theorem small_relation_padded_inverse_rows1to4_1422 (row : Fin 4) (t',
 'paddedSmallU1422 r.1':'paddedSmallUBlock1422 row r.1',
 'using hR t k':'using hR row t k',
 '#print axioms small_relation_padded_first_inverse_row1422':'#print axioms small_relation_padded_inverse_rows1to4_1422',
}
for old,new in repl.items():
 assert old in s,old
 s=s.replace(old,new)
s=s.replace('((((@U@ : Array Nat)[row.val]!) >>> (10*(57*r.val+e.val))) % 1024) % 1009','((((@U@ : Array Nat)[row.val]!) >>> (10*(57*r.val+e.val))) % 1024) % 1009')
(path/'D8SmallRelationRows1to41422.lean').write_text(s.replace('@U@',arr([pack(u.flatten(),10) for u in U])).replace('@Q@',arr(Q)))
