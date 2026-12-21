from pathlib import Path
import numpy as np,sys
s=Path(sys.argv[1]).read_text(); a=np.load(sys.argv[2])
def arr(v): return '#['+','.join(map(arr,v))+']' if isinstance(v,list) else str(v)
vals={'xx':a['raw_x'].tolist(),'yy':a['raw_y'].tolist(),
      'labels8':a['labels8'].tolist(),'labels2':a['labels8'][:14].tolist(),
      'r8':a['relation8'][:,8:].tolist(),'r2':a['relation2'][:,2:].tolist()}
for k,v in vals.items(): s=s.replace('@'+k+'@',arr(v))
assert '@' not in s
p=Path(sys.argv[3]); l=s.index('private def rawX'); r=s.index('private def slots8')
def packed(M):
 for row in M:
  word=sum(int(v)<<(10*i) for i,v in enumerate(row))
  assert all((word>>(10*i))%1024==v for i,v in enumerate(row))
  yield hex(word)
raw='namespace RectangularH3.Case3aD8Gale\n'
for name,bank,dim in [('x','raw_x',13),('y','raw_y',38)]:
 raw += 'private def w'+name+' : Array Nat := #['+','.join(packed(a[bank]))+']\n'
 raw += f'def {name} (t : Fin 437) (i : Fin {dim}) : Int := Int.ofNat ((w{name}[t.val]! >>> (10*i.val)) % 1024)\n'
p.with_name('D8GaleRawData1353.lean').write_text(raw+'end RectangularH3.Case3aD8Gale\n')
p.write_text('import D8GaleRawData1353\n'+s[:l]+s[r:])
