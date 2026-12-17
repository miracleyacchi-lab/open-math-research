import ProjectiveSupportReadout140

/-! Remove the stand-alone stopped-kernel premise from the actual coflag
join using geometry-sized tangent dimensions. This is the exact gate
consumed in the long-third-axis projective record branch. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [DecidableEq C] in
theorem stopped_kernel_gate_of_long_third140
    (R : Submodule K (A × B → K))
    (f : Matrix ((A × B) × C) Unit K) (hR : R ≤ pairSupportPerp139 f)
    (x : A → K) (y : B → K)
    (hLong : finrank K
      ((LinearMap.range (markerTest140 x y).transpose.mulVecLin).map R.mkQ) < Fintype.card C)
    (hGap : let T := (LinearMap.range (markerTest140 x y).transpose.mulVecLin).map R.mkQ
      let B_i : Submodule K ((A × B → K) ⧸ R) :=
        T ⊓ (pairSupportPerp139 f).map R.mkQ
      0 < finrank K B_i ∨ finrank K T + 1 < Fintype.card C) :
    1 < finrank K (LinearMap.ker (markerTest140 x y*conormalMatrix139 f).mulVecLin) := by
  have hdim := stopped_kernel_dimension140 R f hR x y
  dsimp only at hdim hGap
  rcases hGap with hGap|hGap <;> omega

omit [Infinite K] [DecidableEq C] in
theorem stopped_kernel_gate_of_horizontal_vector140
    (R : Submodule K (A × B → K))
    (f : Matrix ((A × B) × C) Unit K) (hR : R ≤ pairSupportPerp139 f)
    (x : A → K) (y : B → K)
    (hLong : finrank K
      ((LinearMap.range (markerTest140 x y).transpose.mulVecLin).map R.mkQ) < Fintype.card C)
    (w : A × B → K)
    (hw : w ∈ LinearMap.range (markerTest140 x y).transpose.mulVecLin)
    (hp : w ∈ pairSupportPerp139 f)
    (hn : w ∉ R) :
    1 < finrank K (LinearMap.ker (markerTest140 x y*conormalMatrix139 f).mulVecLin) := by
  apply stopped_kernel_gate_of_long_third140 R f hR x y hLong
  dsimp only
  left
  let T := (LinearMap.range (markerTest140 x y).transpose.mulVecLin).map R.mkQ
  let B_i : Submodule K ((A × B → K) ⧸ R) := T ⊓ (pairSupportPerp139 f).map R.mkQ
  change 0 < finrank K B_i
  have hb : R.mkQ w ∈ B_i := ⟨⟨w,hw,rfl⟩,⟨w,hp,rfl⟩⟩
  have hz : R.mkQ w ≠ 0 := by
    intro h
    apply hn
    exact (Submodule.Quotient.mk_eq_zero R).mp h
  apply Nat.pos_of_ne_zero
  intro hzero
  have hbot : B_i=⊥ := Submodule.finrank_eq_zero.mp hzero
  rw [hbot,Submodule.mem_bot] at hb
  exact hz hb

#print axioms stopped_kernel_gate_of_long_third140
#print axioms stopped_kernel_gate_of_horizontal_vector140
end
end RectangularH3.Projective
