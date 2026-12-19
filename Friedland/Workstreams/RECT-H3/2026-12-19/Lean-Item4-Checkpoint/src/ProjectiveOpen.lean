import ProjectiveAnchors

/-!
PROJECTIVE_RECORD §1. Projective interpolation on a principal open of
the original (possibly shared) parameter space. No compactness,
numerical tests or genericity assumptions are used.
-/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
variable {K I J D σ : Type*} [Field K] [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq D] [DecidableEq I]

/-- The rows evaluate a common A and the projected radial corrections.
No use of inverses or choices of quotient charts. -/
def observation {R : Type*} [CommRing R] (F : Matrix D J R) (x : I → J → R) :
    Matrix (I × D) ((D × J) ⊕ I) R := of fun id z =>
  z.elim (fun p => if id.2 = p.1 then x id.1 p.2 else 0)
    (fun j => if id.1 = j then (F *ᵥ x id.1) id.2 else 0)

theorem observation_row (F : Matrix D J K) (x : I → J → K)
    (B : Matrix D J K) (s : I → K) (i : I) (d : D) :
    (observation F x *ᵥ Sum.elim (fun p => B p.1 p.2) s) (i,d) =
    (B *ᵥ x i) d + s i * (F *ᵥ x i) d := by
  simp only [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,Fintype.sum_prod_type,
    observation,of_apply,Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul]
  simp only [← Finset.ite_sum_zero, Fintype.sum_ite_eq]
  simp only [mul_comm]

theorem observation_surjective_iff (F : Matrix D J K) (x : I → J → K) :
    Function.Surjective (observation F x).mulVec ↔ Interpolates F x := by
  constructor
  · intro h y
    obtain ⟨z,hz⟩ := h (fun p => y p.1 p.2)
    let B : Matrix D J K := of fun d j => z (.inl (d,j))
    let s : I → K := fun i => z (.inr i)
    have he : Sum.elim (fun p : D × J => B p.1 p.2) s = z := by
      funext p
      cases p <;> rfl
    refine ⟨B,s,fun i d => ?_⟩
    rw [← observation_row,he,hz]
  · intro h y
    obtain ⟨B,s,hz⟩ := h (fun i d => y (i,d))
    refine ⟨Sum.elim (fun p => B p.1 p.2) s,?_⟩
    funext ⟨i,d⟩
    rw [observation_row,hz]

omit [Fintype I] [Fintype D] in
theorem eval_observation (F : Matrix D J (MvPolynomial σ K))
    (x : I → J → MvPolynomial σ K) (w : σ → K) :
    (observation F x).map (eval w) =
      observation (F.map (eval w)) (fun i j => eval w (x i j)) := by
  ext ⟨i,d⟩ z
  cases z <;> simp [observation,Matrix.mulVec_apply_eq_sum,apply_ite (eval w)]

omit [DecidableEq D] [DecidableEq I] in
theorem generic_interpolation (F : Matrix D J (MvPolynomial σ K))
    (x : I → J → MvPolynomial σ K)
    (h : ∃ w : σ → K, Interpolates (F.map (eval w)) (fun i j => eval w (x i j))) :
    Contact.Generic (fun w : σ → K =>
      Interpolates (F.map (eval w)) (fun i j => eval w (x i j))) := by
  classical
  obtain ⟨w,hw⟩ := h
  have hs : Function.Surjective ((observation F x).map (eval w)).mulVec := by
    rw [eval_observation,observation_surjective_iff]
    exact hw
  apply (Contact.generic_surjective (observation F x) ⟨w,hs⟩).mono
  intro y hy
  rwa [eval_observation,observation_surjective_iff] at hy

#print axioms generic_interpolation
end
end RectangularH3.Projective
