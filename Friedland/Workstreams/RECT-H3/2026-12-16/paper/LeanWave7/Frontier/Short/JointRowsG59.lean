import HardRankG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c : ℕ}
abbrev Resid (b c : ℕ) (I J : Type*) [Fintype I] [Fintype J] :=
  Fin (b-Fintype.card I) ⊕ Fin (c-Fintype.card J)

theorem hard_rows_joint {I J : Fin a → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (y : ∀ i, I i → Vec b) (z : ∀ i, J i → Vec c)
    (hy : ∀ i, LinearIndependent ℂ (y i)) (hz : ∀ i, LinearIndependent ℂ (z i))
    (anchor : Fin a → Fin a) (ha : ∀ i, anchor i ≠ i)
    (high : Fin a → Bool)
    (hd : ∀ i, (b-Fintype.card (I i))+(c-Fintype.card (J i)) =
       if high i then a-3 else a-1) (h₄ : 4 ≤ a) :
    Contact.Generic (fun p : TiltPar a b c → ℂ => ∀ i,
      let M := (hardMatrix (y i) (z i) (hy i) (hz i) i (anchor i)).map (eval p)
      if high i then Function.Surjective M.mulVec else Function.Injective M.mulVec) := by
  apply Contact.generic_forall
  intro i
  have he : Fintype.card (Diff i (anchor i)) = a-2 := (Fintype.card_congr (diffLabel i _ (ha i))).symm.trans (Fintype.card_fin _)
  cases h : high i
  · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
    apply hard_low_generic
    simp only [he,Fintype.card_sum,Fintype.card_fin]
    have hh := hd i
    rw [h] at hh
    simp at hh
    omega
  · simp only [↓reduceIte] at hd ⊢
    apply hard_high_generic
    simp only [he,Fintype.card_sum,Fintype.card_fin]
    have hh := hd i
    rw [h] at hh
    simp at hh
    omega

theorem ranknull_high {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : Function.Surjective M.mulVec) (hn : Fintype.card J = Fintype.card I+1) :
    Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 1 := by
  classical
  have H := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [LinearMap.range_eq_top.2 h,finrank_top] at H
  simp only [Module.finrank_fintype_fun_eq_card] at H
  omega

theorem ranknull_low {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : Function.Injective M.mulVec) (hm : Fintype.card I = Fintype.card J+1) :
    Module.finrank ℂ ((I → ℂ) ⧸ LinearMap.range M.mulVecLin) = 1 := by
  classical
  have H := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [LinearMap.ker_eq_bot.2 h,finrank_bot,add_zero] at H
  have Q := Submodule.finrank_quotient_add_finrank (LinearMap.range M.mulVecLin)
  rw [H] at Q
  simp only [Module.finrank_fintype_fun_eq_card] at Q
  omega

theorem hard_dimensions_joint {I J : Fin a → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (y : ∀ i, I i → Vec b) (z : ∀ i, J i → Vec c)
    (hy : ∀ i, LinearIndependent ℂ (y i)) (hz : ∀ i, LinearIndependent ℂ (z i))
    (anchor : Fin a → Fin a) (ha : ∀ i, anchor i ≠ i) (high : Fin a → Bool)
    (hd : ∀ i, (b-Fintype.card (I i))+(c-Fintype.card (J i)) =
       if high i then a-3 else a-1) (h₄ : 4 ≤ a) :
    Contact.Generic (fun p : TiltPar a b c → ℂ => ∀ i,
      let M := (hardMatrix (y i) (z i) (hy i) (hz i) i (anchor i)).map (eval p)
      if high i then
        Function.Surjective M.mulVec ∧ Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 1
      else
        Function.Injective M.mulVec ∧
          Module.finrank ℂ ((Resid b c (I i) (J i) → ℂ) ⧸ LinearMap.range M.mulVecLin) = 1) := by
  classical
  apply Contact.Generic.mono (hard_rows_joint y z hy hz anchor ha high hd h₄)
  intro p hp i
  have hr := hp i
  have hh := hd i
  have he : Fintype.card (Diff i (anchor i)) = a-2 :=
    (Fintype.card_congr (diffLabel i _ (ha i))).symm.trans (Fintype.card_fin _)
  cases h : high i
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hh hr ⊢
    refine ⟨hr,ranknull_low _ hr ?_⟩
    simp only [Resid,Fintype.card_sum,Fintype.card_fin,he,hh]
    omega
  · simp only [h,↓reduceIte] at hh hr ⊢
    refine ⟨hr,ranknull_high _ hr ?_⟩
    simp only [Fintype.card_sum,Fintype.card_fin,he,hh]
    omega

#print axioms hard_rows_joint
#print axioms hard_dimensions_joint
#print axioms ranknull_high
#print axioms ranknull_low
end
end RectangularH3.G59
