from pathlib import Path
import sys
here=Path(__file__).resolve().parent
s=(here/'gen-new-bench.py').read_text().split('tag=f')[0]
sys.argv=sys.argv[:3]+['26','103','205']
exec(s)
g=11
i,j=g-2,g-3
ell=M[i]+M[j]-e[g]
W,Z=recs[i][0],recs[j][1]
r=1
while r<ell and W[r]+Z[ell-1]<=K[g]:r+=1
a0,a1,b0,b1=W[r-1],W[ell-1],Z[ell-r-1],Z[ell-1]
assert r<ell and a0+b1<=K[g] and a1+b0<=K[g]
assert r!=ell//2 and W[ell//2-1]+Z[ell-1]<=K[g] and W[ell-1]+Z[ell-ell//2-1]>K[g]
hop=f'{ell} {r} {a0} {a1} {b0} {b1}'
print('shape receiver, overlap, cut, W0 W1 Z0 Z1, K e',a,b,c,g,hop,K[g],e[g])
(here/'CenteredCutActualAudit.lean').write_text(f'''import B26_103_205
import CenteredCutReceiptAudit
import CenteredPrefixAudit
namespace RectangularH3.Centered.B26_103_205
open Histogram
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
def g : Fin 26 := ⟨11,by decide⟩
def wf (v : Fin (size (gpri g))) : Nat :=
  PrefixAudit.prefixWeight (paint (gpri g)) (size (gpri g)-literalTail (gpri g))
    (diff (gpri g)) g.val v.val
def zf (v : Fin (size (gsec g))) : Nat :=
  PrefixAudit.prefixWeight (paint (gsec g)) (size (gsec g)-literalTail (gsec g))
    (diff (gsec g)) g.val v.val
private theorem whd : diff (gpri g) ≤ size (gpri g)-literalTail (gpri g) := by decide +kernel
private theorem zhd : diff (gsec g) ≤ size (gsec g)-literalTail (gsec g) := by decide +kernel
private theorem wf_eq : w g = wf := by
  funext i
  exact PrefixAudit.rawWeight_eq_prefixWeight _ _ _ _ _ whd
private theorem zf_eq : z g = zf := by
  funext i
  exact PrefixAudit.rawWeight_eq_prefixWeight _ _ _ _ _ zhd
private theorem cutOK : twoCutCheck wf zf (slots g) (cap g) {hop} = true := by decide +kernel
theorem thresholdOK : ∀ t ≤ cap g + 1, paddedCount (slots g) (w g) t +
    paddedCount (slots g) (z g) (cap g + 1 - t) ≤ slots g := by
  rw [wf_eq,zf_eq]
  exact paddedCount_of_twoCutCheck _ _ cutOK
#print axioms thresholdOK
end RectangularH3.Centered.B26_103_205
''')
