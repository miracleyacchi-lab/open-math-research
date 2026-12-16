import re,sys
from pathlib import Path as P
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
seen=[]
files=sorted(P('.').glob('MidSplitClipData[0-9].lean'))
assert len(files)==4
for f in files:
    out=[(n%32,n//32%128,n//4096%256) for n in map(int,re.findall(r'\d{50,}',f.read_text()))]
    assert len(out)==2
    seen+=out
def load(f):
    return [tuple(map(int,row.split())) for row in P(f).read_text().splitlines()]
old=load('unresolved18A')
new=load('unresolved19A')
assert len(set(seen))==8 and len(set(old))==len(old)==200
assert set(seen)<=set(old) and [k for k in old if k not in seen]==new and len(new)==192
print('Wave18 lower unresolved:',len(old))
print('Distinct new keys:',len(set(seen)))
for a,b,c in seen:
    assert 13<=a<=24 and a<=b<=64 and a+b+3<=c<=2*(a+b-2)-6
    r=(a*b*c+a+b+c-3)//(a+b+c-2)
    assert a*b-r>3*b
    print(a,b,c,'R',r)
print('Remaining before independent Wave20 additions:',len(new))
print('Union by named lower probes:',26430-len(new),'/ 26430')
prefix=''.join(f'import {f.stem}\n' for f in files)
keysrc=prefix+'\nnamespace RectangularH3.Packet.SplitClip\n\n'
prefix='''import MidSplitClipKeys
import MidSplitClipGate

/-! Concrete unconditional tangent-grid witnesses from the clipped
three-current checker. These rows do not rely on the untrusted solver. -/
namespace RectangularH3.Packet.SplitClip

'''
def nam(k): return 'grid_'+'_'.join(map(str,k))
def key(k): return ' '.join(map(str,k))
for i,k in enumerate(seen):
    keysrc+=f'''theorem key_{nam(k)} : Flow.InList plan{i//2} {key(k)} :=
  ⟨plan{i//2}[{i%2}]'(by decide), List.getElem_mem (by decide), rfl, rfl, rfl⟩
#print axioms key_{nam(k)}

'''
    prefix+=f'''theorem {nam(k)} : GridSpan {key(k)} (expected {key(k)}) :=
  grid_list (by decide) verify{i//2} key_{nam(k)}
#print axioms {nam(k)}

'''
P('MidSplitClipKeys.lean').write_text(keysrc+'end RectangularH3.Packet.SplitClip\n')
prefix+='''def certified (a b c : ℕ) : Prop :=
  '''+' ∨\n  '.join(f'(a={a} ∧ b={b} ∧ c={c})' for a,b,c in seen)+'''

theorem certified_grid {a b c : ℕ} (hc : certified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hc with '''+' | '.join(['⟨rfl,rfl,rfl⟩']*len(seen))+'\n'
prefix+=''.join(f'  · exact {nam(k)}\n' for k in seen)+'''
#print axioms certified_grid
end RectangularH3.Packet.SplitClip
'''
P('MidSplitClipCovered.lean').write_text(prefix)
