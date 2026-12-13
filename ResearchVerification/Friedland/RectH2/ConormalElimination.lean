import ResearchVerification.Friedland.RectH2.ActualNormalProjection
import ResearchVerification.Friedland.RectH2.ResidualFactorization

/-! Original 206ad431 §3.1: return from the weighted residual chart
to the actual conormal tensor. The auxiliary Laurent equation is a
consequence of the genuine arms at every nonzero parameter. At the
conic base it eliminates the residual slice, hence the entire tensor.
The polynomial finite specialization and construction of the two
factor bases are separate subsequent steps. -/
namespace ResearchVerification.Friedland.RectH2.ConormalElimination

open Matrix WeightedMoments ActualNormalProjection LoewnerNormal

section Slice

variable {N O J K U V : Type}
variable [Fintype N] [Fintype O] [Fintype J] [Fintype K]

def leftFactors (y : N → J → ℂ) : Matrix N J ℂ :=
  Matrix.of y

def rightFactors (owner : O → N) (z : N → K → ℂ) : Matrix K O ℂ :=
  Matrix.of (fun k o => z (owner o) k)

omit [Fintype O] in
theorem slice_left_zero (P : Matrix U N ℂ)
    (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ)
    (F : Fin 3 × J × K → ℂ) (i : Fin 3)
    (hP : P*leftFactors y=0) : P*slices owner y z F i=0 := by
  rw [slice_factorization]
  change P*(leftFactors y * Matrix.of (fun j k => F (i,j,k)) *
    rightFactors owner z)=0
  rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P,hP,Matrix.zero_mul,Matrix.zero_mul]

omit [Fintype N] in
theorem slice_right_zero (Q : Matrix O V ℂ)
    (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ)
    (F : Fin 3 × J × K → ℂ) (i : Fin 3)
    (hQ : rightFactors owner z*Q=0) : slices owner y z F i*Q=0 := by
  rw [slice_factorization]
  change (leftFactors y * Matrix.of (fun j k => F (i,j,k)) *
    rightFactors owner z)*Q=0
  rw [Matrix.mul_assoc _ (rightFactors owner z) Q,hQ,Matrix.mul_zero]

theorem slice_recover [DecidableEq J] [DecidableEq K]
    (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ)
    (L : Matrix J N ℂ) (R : Matrix O K ℂ)
    (hL : L*leftFactors y=1) (hR : rightFactors owner z*R=1)
    (F : Fin 3 × J × K → ℂ) (i : Fin 3)
    (hM : slices owner y z F i=0) : ∀ j k,F (i,j,k)=0 := by
  let A : Matrix J K ℂ := Matrix.of (fun j k => F (i,j,k))
  have hA : A=0 := by
    calc
      A = (1 : Matrix J J ℂ)*A*(1 : Matrix K K ℂ) := by simp
      _ = (L*leftFactors y)*A*(rightFactors owner z*R) := by rw [hL,hR]
      _ = L*(leftFactors y*A*rightFactors owner z)*R := by
        simp only [Matrix.mul_assoc]
      _ = L*slices owner y z F i*R := by rw [slice_factorization]; rfl
      _ = 0 := by rw [hM,Matrix.mul_zero,Matrix.zero_mul]
  intro j k
  exact congrArg (fun M : Matrix J K ℂ => M j k) hA

end Slice

section Conormal
variable {N O J K U V : Type}
variable [Fintype N] [Fintype O] [Fintype J] [Fintype K]
variable [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]

noncomputable def direction (x : N → ℂ) : N → ℂ :=
  fun n => x n^5-1/x n

/-- The divided difference is exactly the Laurent weight on actual
conormal slices, because the genuine full-owner arms kill the diagonal. -/
omit [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] in
theorem conormal_weight (own : N → Bool) (owner : O → N)
    (hown : ∀ o,own (owner o)=true)
    (x : N → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (eps : ℂ) (y : N → J → ℂ) (z : N → K → ℂ)
    (F : Fin 3 × J × K → ℂ)
    (hF : (PartialTangent.matrix own
      (conic x (fun n => x n^2+eps*direction x n)) y z).transpose.mulVec F=0) :
    dividedWeight owner x (direction x) (slices owner y z F 2) =
      LaurentProjection.laurentWeight x (x ∘ owner) (slices owner y z F 2) := by
  have H := (conormal_iff own
    (conic x (fun n => x n^2+eps*direction x n)) y z F).mp hF
  apply LaurentProjection.actual_weight x (x ∘ owner) _ hn
    (fun o => hn (owner o))
  intro n o he
  have h : n=owner o := hx he
  subst n
  exact H.1 (owner o) (hown o) 2

/-- No artificial cross constraints are introduced at a nonzero
deformation parameter. This is the exact original projected identity. -/
theorem conormal_auxiliary (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (own : N → Bool) (owner : O → N) (hown : ∀ o,own (owner o)=true)
    (x : N → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (eps : ℂ) (heps : eps≠0)
    (y : N → J → ℂ) (z : N → K → ℂ)
    (hP : P*leftFactors y=0) (hQ : rightFactors owner z*Q=0)
    (F : Fin 3 × J × K → ℂ)
    (hF : (PartialTangent.matrix own
      (conic x (fun n => x n^2+eps*direction x n)) y z).transpose.mulVec F=0) :
    P*LaurentProjection.laurentWeight x (x ∘ owner)
      (slices owner y z F 2)*Q=0 := by
  have H := actual_identity own owner hown x (direction x) hx eps y z F hF
  rw [conormal_weight own owner hown x hx hn eps y z F hF] at H
  exact projected_equation P Q _ _ _ x (x ∘ owner) eps heps
    (slice_left_zero P owner y z F 2 hP)
    (slice_right_zero Q owner y z F 2 hQ)
    (slice_left_zero P owner y z F 1 hP) H

/-- At the conic base the augmented actual normal system has zero
kernel whenever the residual chart separates its last slice. -/
theorem conormal_base_zero (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (own : N → Bool) (owner : O → N) (hown : ∀ o,own (owner o)=true)
    (x : N → ℂ) (hx : Function.Injective x)
    (y : N → J → ℂ) (z : N → K → ℂ)
    (hP : P*leftFactors y=0) (hQ : rightFactors owner z*Q=0)
    (L : Matrix J N ℂ) (R : Matrix O K ℂ)
    (hL : L*leftFactors y=1) (hR : rightFactors owner z*R=1)
    (hkill : ∀ M : Matrix N O ℂ,
      P*M=0 → M*Q=0 →
      P*diagonal x*M=0 → M*diagonal (x ∘ owner)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ owner) M*Q=0 →
      (∀ o,M (owner o) o=0) → M=0)
    (F : Fin 3 × J × K → ℂ)
    (hF : (PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0)
    (hAux : P*LaurentProjection.laurentWeight x (x ∘ owner)
      (slices owner y z F 2)*Q=0) : F=0 := by
  have hF' : (PartialTangent.matrix own
      (conic x (fun n => x n^2+0*direction x n)) y z).transpose.mulVec F=0 := by
    simpa only [zero_mul,add_zero] using hF
  have H := actual_identity own owner hown x (direction x) hx 0 y z F hF'
  rw [zero_smul,add_zero] at H
  have hPM := slice_left_zero P owner y z F 2 hP
  have hMQ := slice_right_zero Q owner y z F 2 hQ
  have hMom := base_moments P Q _ _ x (x ∘ owner) hPM hMQ
    (slice_left_zero P owner y z F 1 hP)
    (slice_right_zero Q owner y z F 1 hQ) H
  have hC := (conormal_iff own (conic x (fun n => x n^2)) y z F).mp hF
  have hdiag (o : O) : slices owner y z F 2 (owner o) o=0 :=
    hC.1 (owner o) (hown o) 2
  have h2 := hkill _ hPM hMQ hMom.1 hMom.2 hAux hdiag
  have h1 : slices owner y z F 1=0 := by
    simpa only [h2,Matrix.mul_zero,Matrix.zero_mul,add_zero] using H
  have h0 : slices owner y z F 0=0 := by
    ext n o
    have hh := conic_left x (fun n => x n^2) y z F n (owner o) (hC.2.2 n)
    change slices owner y z F 0 n o + x n*slices owner y z F 1 n o +
      x n^2*slices owner y z F 2 n o=0 at hh
    simpa only [h1,h2,Matrix.zero_apply,mul_zero,add_zero] using hh
  funext a
  obtain ⟨i,j,k⟩ := a
  fin_cases i
  · exact slice_recover owner y z L R hL hR F 0 h0 j k
  · exact slice_recover owner y z L R hL hR F 1 h1 j k
  · exact slice_recover owner y z L R hL hR F 2 h2 j k

end Conormal

#print axioms slice_left_zero
#print axioms slice_right_zero
#print axioms slice_recover
#print axioms conormal_weight
#print axioms conormal_auxiliary
#print axioms conormal_base_zero
end ResearchVerification.Friedland.RectH2.ConormalElimination
