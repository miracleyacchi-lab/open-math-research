import SharedSpineActualFreeNormalPoly
import SharedSpineActualSupportMinorPoly
import SharedSpineSchubertSimultaneousPullback

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial Module LinearMap

/-- Same normal free coordinates for every original label: actual local
rank witnesses in this one chart give a simultaneous raw point, with any
other nonzero guard already pulled back into that same chart. -/
theorem actual_all_local_support_pivots_in_one_normal_chart
    {Z q I : Type} [Fintype q] [Fintype I]
    {a b c r w : ℕ}
    (x : Fin r → Fin a → MvPolynomial Z ℂ)
    (y : Fin r → Fin b → MvPolynomial Z ℂ)
    (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ))
    (ρ : I → Vel a b)
    (G : MvPolynomial (Z ⊕ q) ℂ) (hG : G ≠ 0)
    (hOne : ∀ i : Fin r, ∃ (v : Z → ℂ) (u : q → ℂ),
      (actual_static_support_restriction (P.map (eval v) *ᵥ u)
        (fun j => eval v (x i j)) (fun j => eval v (y i j)) ρ).rank = w) :
    ∃ (v : Z → ℂ) (u : q → ℂ), MvPolynomial.eval (Sum.elim v u) G ≠ 0 ∧
      ∀ i : Fin r, ∃ (n q' : Type) (_ : Fintype q') (er : Fin w ⊕ n ≃ I) (ec : Fin w ⊕ q' ≃ Fin c),
      ((actual_static_support_restriction (P.map (eval v) *ᵥ u)
        (fun j => eval v (x i j)) (fun j => eval v (y i j)) ρ).submatrix
        (fun j => er (.inl j)) (fun j => ec (.inl j))).det ≠ 0 := by
  classical
  let N := actual_free_normal_polynomial P
  let X' (i : Fin r) (j : Fin a) := MvPolynomial.rename (Sum.inl : Z → Z ⊕ q) (x i j)
  let Y' (i : Fin r) (j : Fin b) := MvPolynomial.rename (Sum.inl : Z → Z ⊕ q) (y i j)
  have hPoly (i : Fin r) :
      ∃ H : MvPolynomial (Z ⊕ q) ℂ, H ≠ 0 ∧ ∀ (v : Z → ℂ) (u : q → ℂ),
        MvPolynomial.eval (Sum.elim v u) H ≠ 0 →
        ∃ (n q' : Type) (_ : Fintype q') (er : Fin w ⊕ n ≃ I) (ec : Fin w ⊕ q' ≃ Fin c),
        ((actual_static_support_restriction (P.map (eval v) *ᵥ u)
          (fun j => eval v (x i j)) (fun j => eval v (y i j)) ρ).submatrix
          (fun j => er (.inl j)) (fun j => ec (.inl j))).det ≠ 0 := by
    obtain ⟨v,u,hv⟩ := hOne i
    have hR : (actual_static_support_restriction (fun j => eval (Sum.elim v u) (N j))
      (fun j => eval (Sum.elim v u) (X' i j)) (fun j => eval (Sum.elim v u) (Y' i j)) ρ).rank = w := by
      change (actual_static_support_restriction (fun j => eval (Sum.elim v u) (actual_free_normal_polynomial P j))
          (fun j => eval (Sum.elim v u) (X' i j)) (fun j => eval (Sum.elim v u) (Y' i j)) ρ).rank = w
      rw [actual_free_normal_polynomial_eval]
      simpa only [X',Y',actual_free_normal_lift_raw_eval] using hv
    obtain ⟨n,q',hq',er,ec,H,hH,-,hEval⟩ := actual_support_minor_polynomial_guard
      N (X' i) (Y' i) ρ (Sum.elim v u) hR
    refine ⟨H,hH,?_⟩
    intro v' u' h
    refine ⟨n,q',hq',er,ec,?_⟩
    have he := hEval (Sum.elim v' u')
    dsimp only [N] at he
    rw [actual_free_normal_polynomial_eval] at he
    simp only [X',Y',actual_free_normal_lift_raw_eval] at he
    rwa [← he]
  choose H hH using hPoly
  let B := ∏ i : Fin r, H i
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hH i).1)
  have cInf : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hEx : ∃ v : Z ⊕ q → ℂ, eval v (G*B) ≠ 0 := by
    by_contra! hn
    exact mul_ne_zero hG hB (MvPolynomial.funext fun v => (hn v).trans (map_zero _).symm)
  obtain ⟨a,ha⟩ := hEx
  let v : Z → ℂ := a ∘ Sum.inl
  let u : q → ℂ := a ∘ Sum.inr
  have he : Sum.elim v u = a := by funext x; cases x <;> rfl
  have hB' : eval a B ≠ 0 := right_ne_zero_of_mul (by simpa only [map_mul] using ha)
  refine ⟨v,u,?_ ,?_⟩
  · rw [he]
    exact left_ne_zero_of_mul (by simpa only [map_mul] using ha)
  · intro i
    apply (hH i).2
    rw [he]
    have hp : ∏ i : Fin r, eval a (H i) ≠ 0 := by simpa only [B,map_prod] using hB'
    exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)

#print axioms actual_all_local_support_pivots_in_one_normal_chart
end RectangularH3.SharedSpine.Literal
