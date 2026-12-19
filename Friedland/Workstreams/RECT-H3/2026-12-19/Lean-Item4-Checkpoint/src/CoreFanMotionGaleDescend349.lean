import CoreFanMotionSeedPairs343
import CoreFanMotionGaleMarks348

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 1100000 in
/-- A coefficient solution over any full third Gale relation reconstructs
a literal conormal at those physical third marks; this also proves the third
radial arm, without assuming a chosen normalized minor on that competitor. -/
theorem any_gale_word_descends_actual349 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H]
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (Γ : Matrix H (H ⊕ Fin c) ℂ)
    (hZ : (literalThird343 s m).rank=c)
    (hK : LinearMap.ker (literalThird343 s m).mulVecLin=galeRelation Γ)
    {D : H ⊕ Fin c → Type*} [∀ i, Fintype (D i)]
    (B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ)
    (hB : ∀ i j, B i j ∈ seedPairSpace343 m (s i))
    (f : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)
    (hf : fixedPairGale B Γ * f=0) :
    ∃ C : Matrix (Fin a × Fin b) (Fin c) ℂ,
      C * literalThird343 s m=pairValues B f ∧
      literalJac293 m *ᵥ (fun q => C q.1 q.2)=0 := by
  classical
  let Z := literalThird343 s m
  have hTop : LinearMap.range Z.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Z.rank = _
    rw [show Z.rank=c from hZ, Module.finrank_pi,Fintype.card_fin]
  have hSurj := LinearMap.range_eq_top.mp hTop
  let E := (Submodule.quotEquivOfEq _ _ hK.symm).trans
    (Z.mulVecLin.quotKerEquivOfSurjective hSurj)
  have hE (i : H ⊕ Fin c) : E (galeMark Γ i) = Z.col i := by
    change Z.mulVecLin (Pi.single i 1) = _
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  obtain ⟨T,hT,_⟩ := (actual_conormal_iff B Γ f).mp hf
  let S := T.comp E.symm.toLinearMap
  let C := S.toMatrix'
  have HC : C * Z=pairValues B f := by
    apply Matrix.ext
    intro p i
    change (C *ᵥ Z.col i) p=(pairValues B f) p i
    rw [show C=S.toMatrix' from rfl,LinearMap.toMatrix'_mulVec,← hE i,LinearMap.comp_apply]
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hT i p
  let F := (pairValues B f).submatrix _root_.id s.symm
  have hF : C*(Matrix.of m.z).transpose=F := by
    apply Matrix.ext
    intro p i
    have hh := congrFun (congrFun HC p) (s.symm i)
    simpa only [Z,literalThird343,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,
      F,Matrix.submatrix_apply,id_eq,s.apply_symm_apply] using hh
  have hRead (i : H ⊕ Fin c) := (mem_seedPairSpace343 m (s i) _).mp
    (pairValues_in_annihilator B f (fun i => seedPairSpace343 m (s i)) hB i)
  refine ⟨C,HC,literal_kernel_of_descended_word318 m C F hF ?_ ?_ ?_⟩
  · intro i j
    simpa [F] using (hRead (s.symm i)).1 j
  · intro i k
    simpa [F] using (hRead (s.symm i)).2.1 k
  · intro i l
    let P : Matrix Unit (Fin a × Fin b) ℂ := Matrix.of fun _ p => m.x i p.1*m.y i p.2
    have hz : (P*C)*Z=0 := by
      rw [Matrix.mul_assoc,HC]
      ext u j
      exact (hRead j).2.2 i
    obtain ⟨v,hv⟩ := hSurj (Pi.single l 1)
    change Z *ᵥ v = Pi.single l 1 at hv
    have aux : ((P*C)*Z) *ᵥ v=0 := by rw [hz, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec,hv,Matrix.mulVec_single_one] at aux
    exact congrFun aux ()

#print axioms any_gale_word_descends_actual349
end
end RectangularH3.FortyEight.SmallWide
