import CoreFanFrozenActualArc548
import CoreFanActualContactRank370
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap
noncomputable section
variable {a b c r : ℕ} {σ : Type*}
theorem extended_stack_contact_image549
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) :
    ((ker ((extendedStack308 e f).map (eval x)).mulVecLin).map
      (stackContact302.map (eval (x ∘ e))).mulVecLin) = extendedContact308 e f x := by
  rw [extendedStack_eval308]
  exact actual_contact_sum_eq302 _ _
theorem frozen_contact_image549 (u v : Arm293 a b c r → ℂ)
    (hx : ∀ i j, u (i,.inl j) = v (i,.inl j))
    (hy : ∀ i j, u (i,.inr (.inl j)) = v (i,.inr (.inl j))) :
    stackContact302.map (eval u) = stackContact302.map (eval v) := by
  apply Matrix.ext
  rintro ⟨p,q⟩ (⟨i,s⟩|i)
  · rcases s with (j|j)|j
    · simp only [stackContact302,contactImagePoly300,pairPoly300,Matrix.map_apply,Matrix.of_apply,
        Sum.elim_inl]
      split_ifs <;> simp [hy]
    · simp only [stackContact302,contactImagePoly300,pairPoly300,Matrix.map_apply,Matrix.of_apply,
        Sum.elim_inl]
      split_ifs <;> simp [hx]
    · rfl
  · simp [stackContact302,Matrix.map_apply,hx,hy]
theorem scaled_stack_contact_word549
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (u : Arm293 a b c r → ℂ)
    (hx : ∀ i j, u (i,.inl j) = (x ∘ e) (i,.inl j))
    (hy : ∀ i j, u (i,.inr (.inl j)) = (x ∘ e) (i,.inr (.inl j)))
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (A : Matrix (Fin r × Row302 a b c) (Frame302 a b c r) ℂ)
    (d : ℂ) (hd : d ≠ 0)
    (hA : A = d • (extendedStack308 e f).map (eval x)) :
    let X := stackContact302.map (eval u)
    let Z := ((ker A.mulVecLin).map X.mulVecLin).dualAnnihilator
    let G := slices293 (fun j => eval x (f j))
    Z = (extendedContact308 e f x).dualAnnihilator ∧
      ∀ z : Fin r → ℂ, dotProductEquiv ℂ (Fin a × Fin b)
        ((d • (G * (Matrix.of (literalMarkOf294 (x ∘ e)).z).transpose)) *ᵥ z) ∈ Z := by
  dsimp only
  have hker : ker A.mulVecLin = ker ((extendedStack308 e f).map (eval x)).mulVecLin := by
    ext y
    simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,hA,Matrix.smul_mulVec,smul_eq_zero,hd,false_or]
  rw [hker,frozen_contact_image549 u (x ∘ e) hx hy,extended_stack_contact_image549]
  refine ⟨rfl,fun z => ?_⟩
  have h := (actual_flag_support_comparison370 e f x hf).1
  apply h
  let D := (Matrix.of (literalMarkOf294 (x ∘ e)).z).transpose
  refine ⟨d • (D *ᵥ z),?_⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe, Matrix.mulVecLin_apply,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_smul, D]
#print axioms extended_stack_contact_image549
#print axioms scaled_stack_contact_word549
end
end RectangularH3.FortyEight.SmallWide
