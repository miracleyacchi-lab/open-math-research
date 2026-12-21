import re,json,pathlib,sys
B=pathlib.Path.cwd(); D=pathlib.Path('/tmp/h3-d8-local-1159')
core=B/'h3-publish-1139/Verified/D8Pair/BandD8WidePairCore1139.lean'
words=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',core.read_text())]
assert len(words)==494
a=json.loads(pathlib.Path('/tmp/h3-d8-actual-1139/terminal-factors.json').read_text())
print(a.keys())
P=['import BandD8WidePairCore1139','namespace RectangularH3.LowDeficit.BAND.D8Terminal','open D8WidePair1139']
P.append('def lit0 (s : Fin 13) : Nat := (#[\n  '+',\n  '.join(hex(words[38*s+37]) for s in range(13))+'\n] : Array Nat)[s.val]!')
for s in range(13):
    P.append(f'private theorem link0_{s} : pairBasisWord ({s},37) = {hex(words[s*38+37])} := rfl')
P.append('theorem link0 (s : Fin 13) : pairBasisWord (s,37) = lit0 s := by\n  fin_cases s')
for s in range(13):
    P.append(f'  · exact link0_{s}')
P.append('#print axioms link0\nend RectangularH3.LowDeficit.BAND.D8Terminal')
(D/'D8TerminalLocalWords0.lean').write_text('\n'.join(P)+'\n')
N=13; row=0; ww=[words[s*38+37] for s in range(N)]; ls=a["X436"]; rs=a["C"][0]
dot=[sum(t*((w>>(32*k))&1023) for t,w in zip(ls,ww)) for k in range(57)]
assert [x%1009 for x in dot]==rs
cs=[x//1009 for x in dot]
assert max(cs)<40000
def arr(seq):return '(#['+','.join(map(str,seq))+'] : Array Nat)'
S=f'''import D8TerminalLocalWords0
import G29PackedProductRow
namespace RectangularH3.LowDeficit.BAND.D8Terminal
open RectangularH3.Packet.G29Packed D8WidePair1139
open scoped BigOperators
private abbrev base : Nat := 2^32
def l0 (s : Fin 13) : Nat := {arr(ls)}[s.val]!
def r0 (k : Fin 57) : Nat := {arr(rs)}[k.val]!
def q0 (k : Fin 57) : Nat := {arr(cs)}[k.val]!
theorem lit0_mask (s : Fin 13) : lit0 s &&& bandWideMask1139 57 = lit0 s := by
  fin_cases s <;> decide +kernel
theorem lit0_pack :
    (∑ s : Fin 13, l0 s * lit0 s) =
      pack base (List.ofFn r0) + 1009 * pack base (List.ofFn q0) := by
  decide +kernel
theorem l0_bound (s : Fin 13) : l0 s < 1009 := by
  fin_cases s <;> decide +kernel
theorem r0_bound (k : Fin 57) : r0 k < 1009 := by
  fin_cases k <;> decide +kernel
theorem q0_bound (k : Fin 57) : r0 k + 1009*q0 k < base := by
  fin_cases k <;> decide +kernel
#print axioms lit0_mask
#print axioms lit0_pack
#print axioms l0_bound
#print axioms r0_bound
#print axioms q0_bound
end RectangularH3.LowDeficit.BAND.D8Terminal
'''
(D/'D8TerminalLocalCheck0.lean').write_text(S)
