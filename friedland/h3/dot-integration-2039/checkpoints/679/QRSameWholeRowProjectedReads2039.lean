import QRSameWholeRowCorrections2039
import QRGroupCorrLinearV4_2039
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
variable (p:QRPairSpec2039)
local notation "A" => QRLA2039 p
local notation "Bt" => QRLBdst2039 p
local notation "U" => QRLU2039 p
local notation "G" => Fin (qrlNo p-qrlU p)
local notation "Bpos" => {b:Bt//0<b.val}
local notation "D0" => A×Bt
theorem qrWholeLeaderProj (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (g:G) (i:A) (g':G) (d:D0):
    qrGroupSum2039 (qrWholeQ p hD) (qrWholeCorr p hs hm hD (.inl (g,i))) g' d=if g'=g ∧ d.1=i then 1 else 0 := by
  classical
  simp [qrGroupSum2039,qrWholeCorr]
theorem qrWholeFreeProj (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (g:G) (i:A) (b:Bpos) (g':G) (d:D0):
    qrGroupSum2039 (qrWholeQ p hD) (qrWholeCorr p hs hm hD (.inr (g,i,b))) g' d=if g'=g ∧ d.1=i ∧ d.2=b.val then 1 else 0 := by
  classical
  let u:=qrWholeFree p hs hm hD g b
  have hQ:qrWholeQ p hD g' u=if g'=g then 1 else 0:=by
    unfold qrWholeQ u
    rw [qrWholeFreeA]
    by_cases e:g'=g
    · subst g'; simp
    · have ne:qrWholeBottom p hD g≠qrWholeBottom p hD g':=fun z=>e ((qrWholeBottom_inj p hD z).symm)
      simp [e,ne]
  have h0:qrWholeCorr p hs hm hD (.inr (g,i,b)) (.inr g') d=0:=by simp [qrWholeCorr]
  rw [qrGroupSum2039,h0,zero_add,Finset.sum_eq_single u]
  · rw [hQ]
    by_cases eg:g'=g <;> by_cases ea:d.1=i <;> by_cases eb:d.2=b.val <;> simp [qrWholeCorr,u,eg,ea,eb]
  · intro v _ ne
    simp [qrWholeCorr,u,ne]
  · simp
theorem qrWholeOneColumnMem {K U G D H:Type*} [Field K] [Fintype U] [Fintype H] [DecidableEq G] [DecidableEq D]
    (Q:Matrix G U K) (C:H→Matrix (U⊕G) D K) (h:H):qrGroupSum2039 Q (C h)∈LinearMap.range (qrGroupCorrLin2039 Q C) := by
  classical
  let l:H→K:=fun j=>if j=h then 1 else 0
  refine ⟨l,?_⟩
  change qrGroupSum2039 Q (∑ j,l j•C j)=_
  congr 1
  rw [Finset.sum_eq_single h]
  · simp [l]
  · intro j _ ne; simp [l,ne]
  · simp
#print axioms qrWholeLeaderProj
#print axioms qrWholeFreeProj
#print axioms qrWholeOneColumnMem
end
end RectangularH3.FAOriginalQR2039
