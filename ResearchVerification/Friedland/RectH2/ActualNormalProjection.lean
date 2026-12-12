import ResearchVerification.Friedland.RectH2.LoewnerNormal

/-! RECT-H2, 206ad431 §3.1: the actual evaluated conormal slices
satisfy the Loewner normal identity and its two-sided projection.
This uses the original owner labels and actual factor tuples. -/
namespace ResearchVerification.Friedland.RectH2.ActualNormalProjection

open LoewnerNormal Matrix
open scoped BigOperators
variable {R O J K U V : Type}
variable [Fintype J] [Fintype K]

noncomputable def slices (owner : O → R)
    (y : R → J → ℂ) (z : R → K → ℂ)
    (F : Fin 3 × J × K → ℂ) (i : Fin 3) : Matrix R O ℂ :=
  fun a b => slice y z F a (owner b) i

/-- The slices really are Y F_i Z^T on the original tensor. -/
theorem slice_factorization (owner : O → R)
    (y : R → J → ℂ) (z : R → K → ℂ)
    (F : Fin 3 × J × K → ℂ) (i : Fin 3) :
    slices owner y z F i =
      Matrix.of (fun a : R => fun j : J => y a j) *
        Matrix.of (fun j : J => fun k : K => F (i,j,k)) *
        Matrix.of (fun k : K => fun b : O => z (owner b) k) := by
  ext a b
  change (∑ j : J, ∑ k : K, (y a j*z (owner b) k)*F (i,j,k))=_
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.of_apply]
  ring

noncomputable def dividedWeight (owner : O → R)
    (t w : R → ℂ) (M : Matrix R O ℂ) : Matrix R O ℂ :=
  fun a b => ((w a-w (owner b))/(t a-t (owner b)))*M a b

section Actual
variable [Fintype R] [Fintype O] [DecidableEq R] [DecidableEq O]
variable [DecidableEq J] [DecidableEq K]

/-- Derive the full Loewner identity from the original three arms.
The shared diagonal is zero by the actual first arm, not an
additional constraint on abstract matrix entries. -/
theorem actual_identity (own : R → Bool) (owner : O → R)
    (hown : ∀ b, own (owner b)=true)
    (t w : R → ℂ) (ht : Function.Injective t) (eps : ℂ)
    (y : R → J → ℂ) (z : R → K → ℂ)
    (F : Fin 3 × J × K → ℂ)
    (hF : (PartialTangent.matrix own
      (conic t (fun a => t a^2+eps*w a)) y z).transpose.mulVec F=0) :
    slices owner y z F 1 +
      diagonal t * slices owner y z F 2 +
      slices owner y z F 2 * diagonal (t ∘ owner) +
      eps • dividedWeight owner t w (slices owner y z F 2)=0 := by
  have h := (conormal_iff own (conic t (fun a => t a^2+eps*w a)) y z F).mp hF
  ext a b
  simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul,Function.comp_apply,dividedWeight,slices,Matrix.zero_apply]
  by_cases hab : t a=t (owner b)
  · have he : a=owner b := ht hab
    subst a
    have h1 := h.1 (owner b) (hown b) 1
    have h2 := h.1 (owner b) (hown b) 2
    rw [slice_diagonal,slice_diagonal,h1,h2]
    simp
  · have hL := conic_left t (fun a => t a^2+eps*w a)
      y z F a (owner b) (h.2.2 a)
    have hR := conic_right t (fun a => t a^2+eps*w a)
      y z F a (owner b) (h.2.1 (owner b) (hown b))
    have hm := loewner_offdiag (t a) (t (owner b))
      (t a^2+eps*w a) (t (owner b)^2+eps*w (owner b))
      (slice y z F a (owner b) 0)
      (slice y z F a (owner b) 1)
      (slice y z F a (owner b) 2) hab hL hR
    rw [conic_divided_diff (t a) (t (owner b)) eps (w a) (w (owner b)) hab] at hm
    rw [hm]
    ring

end Actual

section Projection
variable [Fintype R] [Fintype O] [DecidableEq R] [DecidableEq O]

/-- The projected auxiliary equation follows from the actual identity
at a nonzero deformation parameter. At no stage is it imposed
independently of the original conormal. -/
theorem projected_equation (P : Matrix U R ℂ) (Q : Matrix O V ℂ)
    (M M1 W : Matrix R O ℂ) (x : R → ℂ) (y : O → ℂ)
    (eps : ℂ) (heps : eps ≠ 0)
    (hP : P*M=0) (hQ : M*Q=0) (hP1 : P*M1=0)
    (h : M1+diagonal x*M+M*diagonal y+eps • W=0) :
    P*W*Q=0 := by
  have hL : P*(diagonal x*M)*Q=0 := by
    rw [← Matrix.mul_assoc P (diagonal x) M,
      Matrix.mul_assoc (P*diagonal x) M Q,hQ,Matrix.mul_zero]
  have hR : P*(M*diagonal y)*Q=0 := by
    rw [← Matrix.mul_assoc P M (diagonal y),hP,Matrix.zero_mul,Matrix.zero_mul]
  have h0 : P*M1*Q=0 := by rw [hP1,Matrix.zero_mul]
  have H := congrArg (fun A : Matrix R O ℂ => P*A*Q) h
  change P*(M1+diagonal x*M+M*diagonal y+eps • W)*Q=P*0*Q at H
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_zero,Matrix.zero_mul,hL,hR,h0,zero_add] at H
  ext i j
  have hj : eps*(P*W*Q) i j=0 := congrFun (congrFun H i) j
  exact (mul_eq_zero.mp hj).resolve_left heps

/-- At the conic base the single-projection equations give the
original additional first moments on BOTH sides of the actual slice. -/
theorem base_moments (P : Matrix U R ℂ) (Q : Matrix O V ℂ)
    (M M1 : Matrix R O ℂ) (x : R → ℂ) (y : O → ℂ)
    (hP : P*M=0) (hQ : M*Q=0) (hP1 : P*M1=0) (hQ1 : M1*Q=0)
    (h : M1+diagonal x*M+M*diagonal y=0) :
    P*diagonal x*M=0 ∧ M*diagonal y*Q=0 := by
  constructor
  · have H := congrArg (fun A : Matrix R O ℂ => P*A) h
    change P*(M1+diagonal x*M+M*diagonal y)=P*0 at H
    rw [Matrix.mul_add,Matrix.mul_add,hP1,← Matrix.mul_assoc P (diagonal x) M,
      ← Matrix.mul_assoc P M (diagonal y),hP,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero] at H
    exact H
  · have H := congrArg (fun A : Matrix R O ℂ => A*Q) h
    change (M1+diagonal x*M+M*diagonal y)*Q=0*Q at H
    rw [Matrix.add_mul,Matrix.add_mul,hQ1,Matrix.mul_assoc (diagonal x) M Q,
      hQ,Matrix.mul_zero,Matrix.zero_mul,zero_add,zero_add] at H
    exact H

end Projection

#print axioms slice_factorization
#print axioms actual_identity
#print axioms projected_equation
#print axioms base_moments
end ResearchVerification.Friedland.RectH2.ActualNormalProjection
