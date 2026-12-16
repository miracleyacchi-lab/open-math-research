"""Losslessly recode the untrusted, independently checked mixed32 data.
The closed-form row order is never inferred by counting dimensions.
Generate only prospective modules; the terminal requires Lean checking."""
from pathlib import Path
import sys,re,hashlib
from transpose import main as transpose,layout,emit,pfx
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
q='10_154_155';K=[*range(125),250]
def tag(h,mode):
 if h<8:return 'direct32'
 if h==8:return 'plain'
 if h<13:return 'zip'
 assert mode in ['plain','zip']
 return mode
def name(h,mode):
 fmt=tag(h,mode)
 if fmt=='direct32':return 'Mixed'+q+'W32B'+str(h)
 return (pfx if fmt=='zip' else 'Mixed'+q+'W35')+'B'+str(h)
def terminal(mode):
 ns='RectangularH3.OrbitFixed28.Five.Radix29'
 body=''.join('import '+name(h,mode)+'\n' for h in K)+f'''import OrbitFiveRadixSound29
import HybridMix154Weights35
import Mathlib.Tactic.FinCases

namespace {ns}
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
/-- One common complex lift from the 251 ordinary degrees. No block
capacity bound is substituted for an actual right inverse. -/
theorem hybrid_grid_10_154_155 : GridSpan 10 154 155 753 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply grid_of_independent_blocks (s:=3) (p:=5) (weightA 10 251) (weightB 10 154 251) (weightC 10 154 155 251)
  intro h
  fin_cases h
'''
 for h in range(251):
  k=min(h,(249-h)%251);assert k in K
  if tag(k,mode)=='zip':
   arg=f'(d:=Packed.U35h{k}) (h:={h})'
   line=f'Packed.from_zipped35 {arg}' if h==k else f'Packed.from_reflected35 {arg} (k:={k}) (by decide)'
   body+=f'  · exact {line} Packed.U35h{k}_ok\n'
  else:
   body+=f'  · exact has_block (a:=10) (b:=154) (c:=155) (s:=3) (n:=251) (h:={h}) (e:={str(k<h).lower()}) (by decide) D10_154_155h{k}_ok\n'
 return body+f'#print axioms hybrid_grid_10_154_155\nend {ns}\n'
if __name__=='__main__':
 src,dst=map(Path,sys.argv[1:3]);mode=sys.argv[3];assert mode in ['zip','plain']
 dst.mkdir(exist_ok=True)
 emit(dst,pfx+'Layout',layout())
 first,last=map(int,sys.argv[4:6]);assert 0<=first<=last<=126
 hashes={l[66:]:l[:64]for l in Path(__file__).with_name('MIX32_SOURCE_SHA256').read_text().splitlines()}
 for h in K[first:last]:
  p=src/f'Mixed10_154_155W32B{h}.lean'
  assert sha(p)==hashes[p.name]
  t=tag(h,mode)
  emit(dst,name(h,mode),p.read_text() if t=='direct32' else transpose(src,h,t=='plain'))
 emit(dst,'HybridMix154Grid35',terminal(mode))
 order=''.join(name(h,mode)+'\n'for h in K)
 p=dst/'hybrid35.order'
 if p.exists():assert p.read_text()==order
 else:
  with p.open('x')as f:f.write(order)
