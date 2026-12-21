from pathlib import Path
import hashlib,sys,numpy as np
p=Path(__file__).parent
f=Path(sys.argv[1]); assert hashlib.sha256(f.read_bytes()).hexdigest()=='094b486810b10d94db109098e29d8443bda0f07397ef6cca0aa7ee96d807593a'
n=np.load(f,allow_pickle=False)['pair_basis']
assert n.shape==(494,57) and n.max()<1009
ns='RectangularH3.Case3aD8Gale'
def chunks(y,m): return '\n'.join(','.join(y[i:i+m])+(',' if i+m<len(y) else '') for i in range(0,len(y),m))
pack=[hex(sum(int(k)<<(40*i) for i,k in enumerate(row))) for row in n]
(p/'D8NWordCache1445.lean').write_text(f'''namespace {ns}
set_option maxRecDepth 30000
private def cacheData1445 : Array Nat := #[
{chunks(pack,2)}]
def nWordCached1445 (i : Fin 13) (j : Fin 38) : Nat :=
  cacheData1445[38*i.val+j.val]!
end {ns}
''')
bb=[0,2,4,6,8,10,12,13]
for k,(i,e) in enumerate(zip(bb,bb[1:])):
 m=e-i
 (p/f'D8NWordShard{k}1445.lean').write_text(f'''import D8GaleArm1422
import D8NWordCache1445

namespace {ns}
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def cacheSlot{k}1445 (u : Fin {m}) : Fin 13 := ⟨{i}+u.val,by omega⟩
theorem nWordShard{k}1445 : ∀ (u : Fin {m}) (j : Fin 38),
    nWord1422 (cacheSlot{k}1445 u) j = nWordCached1445 (cacheSlot{k}1445 u) j := by
  decide +kernel
#print axioms nWordShard{k}1445
end {ns}
''')
lines=[f'import D8NWordShard{k}1445' for k in range(7)]
lines += [f'namespace {ns}', 'theorem nWord_cached_read1445 (i : Fin 13) (j : Fin 38) :', '    nWord1422 i j = nWordCached1445 i j := by']
for k,(lo,hi) in enumerate(zip(bb,bb[1:])):
 if k<6: lines += [f'  by_cases h{k} : i.val < {hi}', '  ·']
 a='    ' if k<6 else '  '
 lines += [a+f'let ii : Fin {hi-lo} := ⟨i.val-{lo},by omega⟩',
           a+f'have he : cacheSlot{k}1445 ii = i := Fin.ext (by dsimp [cacheSlot{k}1445,ii]; omega)',
           a+f'simpa only [he] using nWordShard{k}1445 ii j']
lines+=['#print axioms nWord_cached_read1445',f'end {ns}']
(p/'D8NWordRead1445.lean').write_text('\n'.join(lines)+'\n')
(p/'INPUT-SHA256').write_text(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n')
