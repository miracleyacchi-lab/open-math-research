from pathlib import Path as P
import json,hashlib,numpy as np
d=P(__file__).resolve().parent;s=d/'candidate-202612270120';r=d/'all-four-real-physical-source-level-certificates';j=json.loads((r/'manifest.json').read_bytes());h=lambda a:hashlib.sha256(a).hexdigest();cells=np.load(s/'activeCells.npy').reshape(-1).astype(int);X=np.load(s/'x.npy');Y=np.load(s/'y.npy');U=np.load(s/'active148kernel74.npy');planes=np.load(s/'planes.npy');items=[]
rr=np.arange(148);by=cells//14;bx=cells%14
for o in range(74):
 a,b=['%s-%02d'%(name,o) for name in ['02-owner-active-evaluation','03-owner-native-seven-basis']];f=j['owners'][o];rows=f['rows'];cols=f['columns'];actual=np.zeros((69,148),dtype='int64');actual[by,rr]=X[o,bx];actual[55+bx,rr]=Y[o,by]; assert np.count_nonzero(actual[rows])==286
 aa=r/(a+'.npz');bb=r/(b+'.npz');assert h(aa.read_bytes())==j['catalog'][a]['sha256'];assert h(bb.read_bytes())==j['catalog'][b]['sha256']
 with np.load(aa)as A,np.load(bb)as B:
  assert np.array_equal(A['left'],actual) and np.array_equal(A['right'],U)
  v=A['res'][rows][:,cols];assert np.array_equal(v,B['right'])
  assert np.array_equal(B['res'][:,:67],np.eye(67)) and np.array_equal(B['res'][:,67:],-planes[o,cols[:67]].astype('int64')%1009)
  assert np.array_equal(planes[o,cols[67:]],np.eye(7))
  items.append({'owner':o,'source02':j['catalog'][a]['sha256'],'source03':j['catalog'][b]['sha256'],'physical67x74_u16_le_core':h(np.ascontiguousarray(v.astype('<u2')).tobytes()),'actualSparseTerms':286})
m={'category':'Pure source-level structural identity audit of already immutable native physical arrays; no elimination, no matrix multiplication, no Lean acceptance, no new H3 cut.','marks-source-SHA':'25dc9443f29fcc5004ffafc303039243d947d277ac0db23e6bf294b5ac055b39','receipt-index-SHA':'b626d9d0c1750fa1e19b58700a538aa46e85af7bde492a1bf09cf9c37030c21d','sparse-generator-source':'e38851076b24c15c32d4e00fd40bf1d66ac4484c544fcb32471857a362d61b6c','globalUnitProof':'d6e11b826c1218ea7738558c81119698b9d481834422de5aa5b18ae2081ba19f','verifiedFactsAtEveryOwner':['The same actual x[owner],y[owner] on the same148 cells gives ALL 69x148 integral polar entries.','All 74 copies of the 02 right factor are byte equivalent to the same genuine global native basis.','Exactly 286 possible nonzero physical positions in the true selected rows and no others, all 286 genuinely nonzero in F1009.','Projected result02 on literal row and column order is the exact original source03 input matrix in all 74 cases.','Upper native 03 result equals [I67|-T] with T from the original owner plane and bottom native submatrix I7.'],'entries':items}
v=(json.dumps(m,indent=2,sort_keys=True)+'\n').encode();f=d/'all-74-native-physical-phase02-to03-same-matrix-pullback-with286-entries-source-audit.json'
if f.exists():assert v==f.read_bytes()
else:f.write_bytes(v)
print(len(items),len(v),h(v),'checks: original 69×148 polar, same U, same 67×74 02→03, I67 and original T, I7. No matrix multiplication.')
