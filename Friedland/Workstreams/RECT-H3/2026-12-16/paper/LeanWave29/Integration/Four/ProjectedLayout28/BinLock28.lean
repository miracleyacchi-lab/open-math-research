import BinPerturb28

/-! One real projection for the entire sample family. A nonzero choice
of the shared scalar makes both direct and all completed divided-difference
tests jointly injective. -/
namespace RectangularH3.Four.Bins.Shape
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ} {P : Type*} [Fintype P]

def Separate (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (y : Fin m → P → ℂ)
    (w : Fin J → Fin m → ℂ) (u : ℕ) (Q : Projection P k) : Prop :=
  ∀ v : Cell k l → ℂ,
  (∀ a i, test (z i) (fun p => read (y i) (Q a p)) v=0) →
  (∀ j i, test (z i) (fun p =>
    ∑ h, w j h * diff u (t h) (t i) * read (y h) (Q 0 p)) v=0) →
  v=0

variable [NeZero m] (H : Shape b k l m D J)
    (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
    (hi : Function.Injective t) (ht : ∀ i, t i≠0)

include hi ht in
theorem coded (h : Interpolates k (J+2) t z) :
    ∃ Q : Projection (Seat b k l m J) k,
      Separate t z (H.middle t) (fun j => row t (H.marker j)) (length m l) Q := by
  obtain ⟨r,hr,kill⟩ := H.perturb t z h
  refine ⟨H.code t r,?_⟩
  intro v A R
  apply kill v
  intro j i
  let u := fun p => value m l j.val (t i) p + r * H.leak t j i p
  have cancel (c : ℂ) (hc : c≠0) (a : Fin k → ℂ) (he : ∀ p, a p=c*u p)
      (ha : test (z i) a v=0) : test (z i) u v=0 := by
    rw [show a=(fun p => c*u p) from funext he,scaled] at ha
    exact (mul_eq_zero.mp ha).resolve_left hc
  by_cases h₁ : j.val=J+1
  · refine cancel _ (origin_ne t hi i) _ ?_ (A 0 i)
    intro p
    rw [H.code_direct t hi]
    simp only [u,leak,h₁,if_true,mul_add]
    rw [mul_left_comm (col t i 0) r,←mul_assoc (col t i 0),mul_inv_cancel₀ (origin_ne t hi i),one_mul]
  have hu (p) : u p=value m l j.val (t i) p := by simp [u,leak,h₁]
  by_cases h₀ : j.val=J
  · refine cancel _ (origin_ne t hi i) _ ?_ (A 1 i)
    intro p
    rw [H.code_other t hi,hu,h₀]
  let a : Fin J := ⟨j.val,by omega⟩
  refine cancel _ (mul_ne_zero hr (pow_ne_zero (slack k l m a.val) (ht i))) _ ?_ (R a i)
  intro p
  rw [hu]
  exact H.code_deriv t hi r a (t i) p

omit [NeZero m] in
theorem layout (H' : Shape b k l m D J) :
    ∃ (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
      (y : Fin m → Seat b k l m J → ℂ) (w : Fin J → Fin m → ℂ)
      (Q : Projection (Seat b k l m J) k),
      Function.Injective t ∧ (∀ i, t i≠0) ∧
      Submodule.span ℂ (Set.range y)=⊤ ∧ (∀ j, ∑ i, w j i • y i=0) ∧
      Separate t z y w (length m l) Q := by
  let _ : NeZero m := ⟨H'.positive.ne'⟩
  obtain ⟨t,z,hi,ht,h⟩ := interpolation H'.positive H'.hm H'.right
  obtain ⟨Q,hQ⟩ := H'.coded t z hi ht h
  exact ⟨t,z,H'.middle t,fun j => row t (H'.marker j),Q,hi,ht,H'.spans t hi,H'.zero_rows t hi,hQ⟩

#print axioms coded
#print axioms layout
end
end RectangularH3.Four.Bins.Shape
