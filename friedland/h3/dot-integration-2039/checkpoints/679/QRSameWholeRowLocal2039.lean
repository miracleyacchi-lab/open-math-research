import QRSameWholeRowProjectedReads2039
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
local notation "H" => QRWholeH2039 p
local notation "D0" => A×Bt
theorem qrWholeUnitMem (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (g:G) (d:D0):
    qrGroupUnit2039 (K:=ℂ) g d∈LinearMap.range (qrGroupCorrLin2039 (qrWholeQ p hD) (qrWholeCorr p hs hm hD)) := by
  classical
  let Q:=qrWholeQ p hD
  let C:=qrWholeCorr p hs hm hD
  let R:=LinearMap.range (qrGroupCorrLin2039 Q C)
  change qrGroupUnit2039 g d∈R
  by_cases hb:0<d.2.val
  · let b:Bpos:=⟨d.2,hb⟩
    have mem:=qrWholeOneColumnMem Q C (.inr (g,d.1,b))
    have eq:qrGroupSum2039 Q (C (.inr (g,d.1,b)))=qrGroupUnit2039 g d:=by
      ext g' j
      change qrGroupSum2039 (qrWholeQ p hD) (qrWholeCorr p hs hm hD (.inr (g,d.1,b))) g' j=_
      rw [qrWholeFreeProj]
      simp [qrGroupUnit2039,Prod.ext_iff,b]
    rw [eq] at mem
    exact mem
  · have lm:qrGroupSum2039 Q (C (.inl (g,d.1)))∈R:=qrWholeOneColumnMem Q C _
    have sm:(∑b:Bpos,qrGroupSum2039 Q (C (.inr (g,d.1,b))))∈R:=by
      apply Submodule.sum_mem
      intro b _
      exact qrWholeOneColumnMem Q C _
    have dm:=Submodule.sub_mem R lm sm
    have eq:qrGroupSum2039 Q (C (.inl (g,d.1)))-(∑b:Bpos,qrGroupSum2039 Q (C (.inr (g,d.1,b))))=qrGroupUnit2039 g d:=by
      ext g' j
      simp only [Matrix.sub_apply,Matrix.sum_apply,Q,C,qrWholeLeaderProj,qrWholeFreeProj,qrGroupUnit2039,Prod.ext_iff]
      by_cases eg:g'=g
      · by_cases ea:j.1=d.1
        · simp only [eg,ea,true_and]
          by_cases hj:0<j.2.val
          · let bj:Bpos:=⟨j.2,hj⟩
            have z:(∑b:Bpos,if j.2=b.val then (1:ℂ) else 0)=1:=by
              rw [Finset.sum_eq_single bj]
              · simp [bj]
              · intro b _ ne
                have en:j.2≠b.val:=fun h=>ne (Subtype.ext h.symm)
                simp [en]
              · simp
            have en:j.2≠d.2:=fun e=>hb (e ▸ hj)
            simp [z,en]
          · have z:(∑b:Bpos,if j.2=b.val then (1:ℂ) else 0)=0:=by
              apply Finset.sum_eq_zero
              intro b _
              have en:j.2≠b.val:=fun e=>hj (e.symm ▸ b.property)
              simp [en]
            have e:j.2=d.2:=Fin.ext (by omega)
            simp [z,e]
        · simp [eg,ea]
      · simp [eg]
    rw [eq] at dm
    exact dm
theorem qrWholeProjected (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (B:Matrix (QRLP2039 p) D0 ℂ):
    ∀S:Matrix G D0 ℂ,∃Y:Matrix G (QRLP2039 p) ℂ,∃l:H→ℂ,
      Y*B+qrGroupSum2039 (qrWholeQ p hD) (∑h,l h•qrWholeCorr p hs hm hD h)=S := by
  classical
  intro S
  let Q:=qrWholeQ p hD
  let C:=qrWholeCorr p hs hm hD
  let R:=LinearMap.range (qrGroupCorrLin2039 Q C)
  have e:(∑g:G,∑d:D0,S g d•qrGroupUnit2039 g d)=S:=by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,qrGroupUnit2039]
    rw [Finset.sum_eq_single i]
    · simp only [true_and]
      rw [Finset.sum_eq_single j]
      · simp
      · intro d _ ne; simp [Ne.symm ne]
      · simp
    · intro g _ ne; simp [Ne.symm ne]
    · simp
  have mem:S∈R:=by
    rw [←e]
    apply Submodule.sum_mem
    intro g _
    apply Submodule.sum_mem
    intro d _
    exact Submodule.smul_mem R _ (qrWholeUnitMem p hs hm hD g d)
  obtain ⟨l,hl⟩:=mem
  change qrGroupSum2039 Q (∑h,l h•C h)=S at hl
  refine ⟨0,l,?_⟩
  simpa only [zero_mul,zero_add] using hl
theorem qrSameMarkedWholeRowLocal2039 (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hU:qrlU p≤qrlNo p) (hD:qrlNo p-qrlU p≤qrla p-qrlk p):QRLocalWitness2039 p := by
  classical
  let oe:=qrWholeOrdE p hU
  let de: D0≃QRLD2039 p:=(qrLocalRecvE2039 p).symm
  let D:=qrWholeFactors p hs hD oe
  let Q:=qrWholeQ p hD
  let B:Matrix (QRLP2039 p) D0 ℂ:=fun i d=>qrlocalB p D i (de d)
  let C:=qrWholeCorr p hs hm hD
  have onto:=qrGroupAmbientSurj2039 Q B C (qrWholeProjected p hs hm hD B)
  refine ⟨D,?_⟩
  exact v4_actual_subfamily_into_full oe de id id (qrWholeCorrMap p hs hm hD oe)
    (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D)
    (qrGroupFree2039 Q) B C
    (qrWholeA0Read p hs hD oe) (fun _ _=>rfl) (qrWholeCorrRead p hs hm hD oe)
    (augmentMatrix_formula_of_surjective (qrGroupFree2039 Q) B C onto)
#print axioms qrSameMarkedWholeRowLocal2039
end
end RectangularH3.FAOriginalQR2039
