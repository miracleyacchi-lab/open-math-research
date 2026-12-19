import CoreFanRawWordAll308
import KernelOrbit28

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact

theorem fan_defect_slice_gram315 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (h : ¬ ComplexSpan a b c r) (e : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
        ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
        Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
          id (e ∘ Sum.inl)).mulVec) :
    ∃ x : Arm293 a b c r ⊕ J → ℂ,
      let u := x ∘ Sum.inl
      let f := fun i => eval x (fanRawWord307 e i)
      ((literalJacPoly294 a b c r).map (eval u)) *ᵥ f = 0 ∧
      (∀ m : Mark293 a b c r, (literalJac293 m).rank ≤ (literalJac293 (literalMarkOf294 u)).rank) ∧
      ∀ (m : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
        (literalJac293 m).rank = (literalJac293 (literalMarkOf294 u)).rank →
        literalJac293 m *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 f).rank := by
  obtain ⟨m,f,_,_,hf,hmax,hslice⟩ := literal_max_defect293 h
  let H := literalJacPoly294 a b c r
  let z := literalMarkPack294 m
  have hz : H.map (eval z) = literalJac293 m := by
    dsimp only [H,z]
    rw [eval_literalJac294,literalMarkOf_pack294]
  have hm (u : Arm293 a b c r → ℂ) :
      (H.map (eval u)).rank ≤ (H.map (eval z)).rank := by
    rw [hz,show H = _ from rfl,eval_literalJac294]
    exact hmax _
  have hfm : (H.map (eval z)).mulVec f = 0 := by rw [hz]; exact hf
  obtain ⟨w,hw,hg⟩ := RectangularH3.FortyEight.section_at_max28 H z
    (by exact hm) f hfm
  let N : Matrix (Fin a × Fin b) (Fin c) (MvPolynomial (Arm293 a b c r) ℂ) :=
    Matrix.of fun p j => w (p,j)
  have hN (u : Arm293 a b c r → ℂ) : N.map (eval u) = slices293 (eval u ∘ w) := by
    ext i j
    rfl
  obtain ⟨u,hgu,hru,hsu,hGram⟩ :=
    ((hg.and ((fan_generic_poly_rank294 H z).and
      ((fan_generic_poly_rank294 N z).and (fan_raw_gram_open299 e hSeed))))).nonempty
  have hD : eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 e) ≠ 0 := by
    rw [fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307]
    exact hGram.ne_zero
  obtain ⟨x,hx,hxw⟩ := fan_raw_word_all308 e u (hR u) hD _ hgu
  refine ⟨x,?_⟩
  dsimp only
  rw [hx,hxw]
  have hrank : (literalJac293 (literalMarkOf294 u)).rank = (literalJac293 m).rank := by
    rw [hz,show H = _ from rfl,eval_literalJac294] at hru
    exact (hmax _).antisymm hru
  refine ⟨hgu,fun y => (hmax y).trans hrank.symm.le,fun y g hy hG => ?_⟩
  rw [hrank] at hy
  rw [hN,hN,hw] at hsu
  exact (hslice y g hy hG).trans hsu

theorem fan_defect_slice_max_open315 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (h : ¬ ComplexSpan a b c r) (e : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
        ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
        Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
          id (e ∘ Sum.inl)).mulVec) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let f := fun i => eval x (fanRawWord307 e i)
      ((literalJacPoly294 a b c r).map (eval u)) *ᵥ f = 0 ∧
      (∀ m : Mark293 a b c r, (literalJac293 m).rank ≤ (literalJac293 (literalMarkOf294 u)).rank) ∧
      ∀ (m : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
        (literalJac293 m).rank = (literalJac293 (literalMarkOf294 u)).rank →
        literalJac293 m *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 f).rank) := by
  obtain ⟨z,_,hz,hzS⟩ := fan_defect_slice_gram315 h e hR hSeed
  let N : Matrix (Fin a × Fin b) (Fin c) (MvPolynomial (Arm293 a b c r ⊕ J) ℂ) :=
    Matrix.of fun p j => fanRawWord307 e (p,j)
  have hN (x : Arm293 a b c r ⊕ J → ℂ) :
      N.map (eval x) = slices293 (fun i => eval x (fanRawWord307 e i)) := by
    ext i j
    rfl
  let H := (literalJacPoly294 a b c r).map (rename Sum.inl : _ →ₐ[ℂ] MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
  have hH (x : Arm293 a b c r ⊕ J → ℂ) :
      H.map (eval x) = literalJac293 (literalMarkOf294 (x ∘ Sum.inl)) := by
    rw [← eval_literalJac294]
    ext i j
    simp [H,eval_rename]
  refine (((fan_raw_word_den_open307 e hSeed).and
    ((fan_generic_poly_rank294 H z).and (fan_generic_poly_rank294 N z)))).mono ?_
  intro x ⟨hD,hJ,hS⟩
  rw [hH,hH] at hJ
  rw [hN,hN] at hS
  have he := hJ.antisymm (hz _)
  refine ⟨fan_raw_word_literal_kernel307 e x (hR _) hD,fun y => (hz y).trans hJ,?_⟩
  intro y g hy hg
  exact (hzS y g (hy.trans he.symm) hg).trans hS

#print axioms fan_defect_slice_max_open315
#print axioms fan_defect_slice_gram315
end RectangularH3.FortyEight.SmallWide
