import FlexReal29

/-! Full projected witness, including the one-coordinate deficit. -/
namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open scoped BigOperators
open Shape (Separate Projection test value scaled)
variable {b k l m D J : ℕ} [NeZero m] (S : Order k l m J) (H : Flex b k l m D J)
    (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
    (hi : Function.Injective t) (ht : ∀ i, t i≠0)

include hi ht in
theorem coded (h : Interpolates k (J+2) t z) :
    ∃ Q : Projection (S.Seat b) k,
      Separate t z (S.middle H t) (fun j => row t (S.marker H j)) (S.size+1) Q := by
  obtain ⟨r,hr,kill⟩ := S.perturb H t z h
  refine ⟨S.code H t r,?_⟩
  intro v A R
  apply kill v
  intro j i
  let u := fun p => value m l j.val (t i) p + r * S.leak H t j i p
  have cancel (c : ℂ) (hc : c≠0) (a : Fin k → ℂ) (he : ∀ p, a p=c*u p)
      (ha : test (z i) a v=0) : test (z i) u v=0 := by
    rw [show a=(fun p => c*u p) from funext he,scaled] at ha
    exact (mul_eq_zero.mp ha).resolve_left hc
  by_cases h₁ : j.val=J+1
  · refine cancel _ (origin_ne t hi i) _ ?_ (A 0 i)
    intro p
    rw [S.code_direct H t hi]
    simp only [u,leak,h₁,if_true,mul_add]
    rw [mul_left_comm (col t i 0) r,←mul_assoc (col t i 0),mul_inv_cancel₀ (origin_ne t hi i),one_mul]
  have hu (p) : u p=value m l j.val (t i) p := by simp [u,leak,h₁]
  by_cases h₀ : j.val=J
  · refine cancel _ (origin_ne t hi i) _ ?_ (A 1 i)
    intro p
    rw [S.code_other H t hi,hu,h₀]
  let a : Fin J := S.σ.symm ⟨j.val,by omega⟩
  have ha : (S.σ a).val=j.val := by simp [a]
  refine cancel _ (mul_ne_zero hr (pow_ne_zero (S.size-width k l m (S.σ a).val) (ht i))) _ ?_ (R a i)
  intro p
  rw [hu,←ha]
  exact S.code_deriv H t hi r a (t i) p

omit [NeZero m] in
theorem layout (H' : Flex b k l m D J) :
    ∃ (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
      (y : Fin m → S.Seat b → ℂ) (w : Fin J → Fin m → ℂ)
      (Q : Projection (S.Seat b) k),
      Function.Injective t ∧ Submodule.span ℂ (Set.range y)=⊤ ∧ (∀ j, ∑ i, w j i • y i=0) ∧
      Separate t z y w (S.size+1) Q := by
  let _ : NeZero m := ⟨H'.positive.ne'⟩
  obtain ⟨t,z,hi,ht,h⟩ := interpolation H'.positive H'.hm H'.right
  obtain ⟨Q,hQ⟩ := S.coded H' t z hi ht h
  exact ⟨t,z,S.middle H' t,fun j => row t (S.marker H' j),Q,hi,
    S.spans H' t hi,S.zero_rows H' t hi,hQ⟩

#print axioms coded
#print axioms layout
end
end RectangularH3.Four.Bins.Flex.Order
