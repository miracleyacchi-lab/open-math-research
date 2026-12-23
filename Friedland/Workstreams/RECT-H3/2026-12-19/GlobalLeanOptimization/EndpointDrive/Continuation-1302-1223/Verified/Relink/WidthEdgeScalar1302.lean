import WidthShiftActual1302
import WidthQuotientActual1140
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- The exact scalar normalisation used to isolate the chosen old edge
endpoint in §5.3 and §5.6. This equality holds with every real old
first-factor coefficient x, including its perturbation. -/
theorem normalised_edge_sum1302 {A : Type*} [Fintype A]
    (s : A→ℂ) (p q : A) (x F0 F1 : A→ℂ)
    (hF : ∀ i,F0 i=-(s i)*F1 i) :
    ((∑ i,x i*F0 i)+s q*(∑ i,x i*F1 i))/(s q-s p) =
      ∑ i,x i*((s q-s i)/(s q-s p))*F1 i := by
  simp only [hF,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A conormal of the literal projected matrix is a conormal of the same
full matrix after zero-extension, and its own arms force both row strips
to obey the actual slope readback. New marks are not reselected. -/
theorem own_from_quotient_zero1302 {E A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (s : A→ℂ)
    (v : FullRaw E A B C→ℂ) (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s v)ᵀ.mulVec q=0) :
    (∀ i j,∑ k,eval v (rawZ1140 s (.inr i) k)*extendStress1140 q (i,j,k)=0) ∧
      (∀ i k,∑ j,eval v (rawY1140 s (.inr i) j)*extendStress1140 q (i,j,k)=0) := by
  let Q := extendStress1140 q
  let x : E⊕A→A→ℂ := fun e i => eval v (rawX1140 e i)
  let y : E⊕A→Plus B→ℂ := fun e j => eval v (rawY1140 s e j)
  let z : E⊕A→Plus C→ℂ := fun e k => eval v (rawZ1140 s e k)
  have hh : ((tangent1140 x y z)ᵀ).mulVec Q=0 := by
    have hM : ((fullTangent1140 s).map (eval v))=tangent1140 x y z := by
      rw [fullTangent1140,tangent_map1140]
    rw [←hM,show Q=extendStress1140 q by rfl,extendStress_transpose1140]
    exact hq
  have hx (i j : A) : x (.inr i) j=if i=j then 1 else 0 := by
    simp [x,rawX1140]
  constructor
  · intro i j
    have h := congrFun hh (.inr i,.inr (.inl j))
    rw [transpose_second1140,Finset.sum_eq_single i] at h
    · simpa [hx,z] using h
    · intro k _ hk
      simp [hx,Ne.symm hk]
    · simp
  · intro i k
    have h := congrFun hh (.inr i,.inr (.inr k))
    rw [transpose_third1140,Finset.sum_eq_single i] at h
    · simpa [hx,y] using h
    · intro j _ hj
      simp [hx,Ne.symm hj]
    · simp

/-- Reading the B strip at the added first coordinate is exactly minus
the slope times the reading at the added second coordinate. -/
theorem old_B_sum_slope1302 {A B C : Type*} [Fintype B] [Fintype C]
    (s : A→ℂ) (Q : Ten A (Plus B) (Plus C)→ℂ)
    (v : A→C→ℂ) (hOld : ∀ i b c,Q (i,.inl b,.inl c)=0)
    (hOwn : ∀ i j,∑ k,addSlope1140 (v i) (s i) k*Q (i,j,k)=0)
    (y : B→ℂ) (i : A) :
    (∑ b,y b*Q (i,.inl b,.inr 0)) =
      -(s i)*(∑ b,y b*Q (i,.inl b,.inr 1)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [old_strip_B1140 (fun j k=>Q (i,j,k)) (v i) (s i) (hOld i) (hOwn i) b]
  ring

theorem old_C_sum_slope1302 {A B C : Type*} [Fintype B] [Fintype C]
    (s : A→ℂ) (Q : Ten A (Plus B) (Plus C)→ℂ)
    (u : A→B→ℂ) (hOld : ∀ i b c,Q (i,.inl b,.inl c)=0)
    (hOwn : ∀ i k,∑ j,addSlope1140 (u i) (s i) j*Q (i,j,k)=0)
    (z : C→ℂ) (i : A) :
    (∑ c,z c*Q (i,.inr 0,.inl c)) =
      -(s i)*(∑ c,z c*Q (i,.inr 1,.inl c)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [old_strip_C1140 (fun j k=>Q (i,j,k)) (u i) (s i) (hOld i) (hOwn i) c]
  ring

#print axioms normalised_edge_sum1302
#print axioms own_from_quotient_zero1302
#print axioms old_B_sum_slope1302
#print axioms old_C_sum_slope1302
end RectangularH3.WidthStep
