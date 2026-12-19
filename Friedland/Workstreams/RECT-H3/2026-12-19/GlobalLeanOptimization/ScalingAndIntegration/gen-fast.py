from pathlib import Path
here=Path(__file__).resolve().parent
for tag,a in [('B25_75_155',25),('B31_93_190',31),('B47_141_323',47)]:
 for j in [0,a//2,a-1]:
  old=here/f'{tag}Old{j:02}.lean'
  s=old.read_text()
  def oldthreshold():
   return '''
theorem thresholdOK : ∀ t ≤ cap g + 1, paddedCount (slots g) (w g) t +
    paddedCount (slots g) (z g) (cap g + 1 - t) ≤ slots g :=
  paddedCount_of_overlapReceiptCheck (w g) (z g) _ _ _ _ capOK
'''
  if 'thresholdOK' not in s: old.write_text(s.replace('#print axioms capOK',oldthreshold()+'#print axioms thresholdOK'))
  s=f'''import {tag}
import CenteredDirectAudit
import CenteredPrefixAudit
namespace RectangularH3.Centered.{tag}
open Histogram
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
def g : Fin {a} := ⟨{j},by decide⟩
def wf (v : Fin (size (gpri g))) : Nat :=
  PrefixAudit.prefixWeight (paint (gpri g)) (size (gpri g)-literalTail (gpri g))
    (diff (gpri g)) g.val v.val
def zf (v : Fin (size (gsec g))) : Nat :=
  PrefixAudit.prefixWeight (paint (gsec g)) (size (gsec g)-literalTail (gsec g))
    (diff (gsec g)) g.val v.val
private theorem whd : diff (gpri g) ≤ size (gpri g)-literalTail (gpri g) := by decide +kernel
private theorem zhd : diff (gsec g) ≤ size (gsec g)-literalTail (gsec g) := by decide +kernel
private theorem wfOK : cachedAgreement wf (wc g) := by decide +kernel
private theorem zfOK : cachedAgreement zf (zc g) := by decide +kernel
private theorem wf_eq : w g = wf := by
  funext i
  exact PrefixAudit.rawWeight_eq_prefixWeight _ _ _ _ _ whd
private theorem zf_eq : z g = zf := by
  funext i
  exact PrefixAudit.rawWeight_eq_prefixWeight _ _ _ _ _ zhd
private theorem cacheCap : directReceiptCheck (wc g) (zc g)
    (permAt pa g) (permAt pi g) (permAt qa g) (permAt qi g) (slots g) (cap g) = true := by decide +kernel
private theorem cacheDemand : demandCached g := by decide +kernel

theorem thresholdOK : ∀ t ≤ cap g + 1, paddedCount (slots g) (w g) t +
    paddedCount (slots g) (z g) (cap g + 1 - t) ≤ slots g := by
  rw [wf_eq,zf_eq]
  exact paddedCount_of_cachedDirect _ _ _ _ _ _ _ _ wfOK zfOK cacheCap

theorem demandOK : demand g :=
  demand_of_cache g cacheDemand (wf_eq.symm ▸ wfOK) (zf_eq.symm ▸ zfOK)

#print axioms thresholdOK
#print axioms demandOK
end RectangularH3.Centered.{tag}
'''
  (here/f'{tag}Fast{j:02}.lean').write_text(s)
