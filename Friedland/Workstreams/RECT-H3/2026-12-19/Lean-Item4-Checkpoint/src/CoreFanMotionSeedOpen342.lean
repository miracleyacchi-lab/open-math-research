import CoreFanMotionSeedNormalize341
import CoreFanDefectSlice315

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section

def literalThird343 {a b c r : ℕ} {H : Type*}
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r) : Matrix (Fin c) (H ⊕ Fin c) ℂ :=
  Matrix.of fun i j => m.z (s j) i

/-- The selected physical complement is invertible on a principal open of the
same raw Gram mark coordinates, even after adding free conormal variables. -/
theorem fan_literal_third_pivot342 {a b c r : ℕ} {H J : Type*}
    (s : H ⊕ Fin c ≃ Fin r) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      IsUnit ((literalThird343 s (literalMarkOf294 (x ∘ Sum.inl))).submatrix
        _root_.id Sum.inr).det) := by
  classical
  let A : Matrix (Fin c) (Fin c) (MvPolynomial (Arm293 a b c r ⊕ J) ℂ) :=
    Matrix.of fun i j => X (.inl (s (.inr j), .inr (.inr i)))
  let x₀ : Arm293 a b c r ⊕ J → ℂ := fun q => match q with
    | .inl (t,.inr (.inr i)) => match s.symm t with
      | .inl _ => 0
      | .inr j => (1 : Matrix (Fin c) (Fin c) ℂ) i j
    | _ => 0
  have he (x : Arm293 a b c r ⊕ J → ℂ) :
      A.map (eval x) = (literalThird343 s (literalMarkOf294 (x ∘ Sum.inl))).submatrix
        _root_.id Sum.inr := by ext i j; simp [A,literalThird343,literalMarkOf294]
  have hx : A.map (eval x₀) = 1 := by ext i j; simp [A,x₀]
  refine ⟨A.det, ?_, fun x h => ?_⟩
  · intro h0
    have h := congrArg (eval x₀) h0
    rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply,hx,Matrix.det_one] at h
    exact one_ne_zero h
  · rw [RingHom.map_det,RingHom.mapMatrix_apply,he] at h
    exact isUnit_iff_ne_zero.mpr h

theorem fan_defect_gale_seed_open342 {a b c r : ℕ} {H I J : Type*}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (s : H ⊕ Fin c ≃ Fin r)
    (h : ¬ ComplexSpan a b c r) (e : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        id (e ∘ Sum.inl)).mulVec) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let m := literalMarkOf294 u
      let C := slices293 (fun i => eval x (fanRawWord307 e i))
      let Z := literalThird343 s m
      let Γ := normalizedSeedGale341 Z
      literalJac293 m *ᵥ (fun q => C q.1 q.2)=0 ∧
      (∀ n : Mark293 a b c r, (literalJac293 n).rank ≤ (literalJac293 m).rank) ∧
      (∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
        (literalJac293 n).rank = (literalJac293 m).rank →
        literalJac293 n *ᵥ g = 0 → (slices293 g).rank ≤ C.rank) ∧
      IsUnit (Z.submatrix _root_.id Sum.inr).det ∧
      Γ.submatrix _root_.id Sum.inl=1 ∧ Γ.rank=Fintype.card H ∧ (C*Z)*Γ.transpose=0) := by
  apply ((fan_defect_slice_max_open315 h e hR hSeed).and (fan_literal_third_pivot342 s)).mono
  intro x ⟨⟨hJ,hM,hC⟩,hS⟩
  dsimp only
  rw [eval_literalJac294] at hJ
  let Z := literalThird343 s (literalMarkOf294 (x ∘ Sum.inl))
  let C := slices293 (fun i => eval x (fanRawWord307 e i))
  obtain ⟨hp,hr,_,_⟩ := normalized_seed_gale341 Z hS
  exact ⟨hJ,hM,hC,hS,hp,hr,(descended_seed_gale341 Z C hS).1⟩

#print axioms fan_literal_third_pivot342
#print axioms fan_defect_gale_seed_open342
end
end RectangularH3.FortyEight.SmallWide
