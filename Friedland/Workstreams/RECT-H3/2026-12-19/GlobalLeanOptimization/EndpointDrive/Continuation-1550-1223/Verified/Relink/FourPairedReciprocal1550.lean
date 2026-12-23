import FourV24PhysicalMark1442
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Exact reciprocal velocity term of V24 §6.21. Its completed quotient
acts on the same weights and labels, with only the original ordinary
diagonal subtracted. The equal-slope partner has zero donor weight,
so no illicit equal-slope division is performed. -/
theorem paired_reciprocal_weight1550 {r:ℕ}
    (t w Y:Fin r→ℂ) (i:Fin r) (A e:ℂ)
    (hA:∀j,t j≠A) (ht:∀j,j≠i→w j≠0→t j≠t i) :
    (∑ j,evenDivisorDifferenceWeight1225 t w i j*
      (-(t j-A)⁻¹*e - (-(t i-A)⁻¹*e))*Y j)=
      e*((∑j,(t j-A)⁻¹*(t i-A)⁻¹*w j*Y j) -
        (t i-A)⁻¹*(t i-A)⁻¹*w i*Y i) := by
  classical
  have hf(j:Fin r):
      evenDivisorDifferenceWeight1225 t w i j*
        (-(t j-A)⁻¹*e - (-(t i-A)⁻¹*e))*Y j =
        e*((t j-A)⁻¹*(t i-A)⁻¹*w j*Y j-
          (if j=i then (t i-A)⁻¹*(t i-A)⁻¹*w i*Y i else 0)) := by
    by_cases hj:j=i
    · subst j
      simp [evenDivisorDifferenceWeight1225]
    · by_cases hw:w j=0
      · simp [evenDivisorDifferenceWeight1225,hj,hw]
      · have hd:t j-t i≠0:=sub_ne_zero.mpr (ht j hj hw)
        simp only [evenDivisorDifferenceWeight1225,if_neg hj,sub_zero]
        field_simp [hd,sub_ne_zero.mpr (hA j),sub_ne_zero.mpr (hA i)]
        ring
  simp_rw [hf]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  simp

/-- Real original first-order marked dependency for the two velocity
components h1 * t^u − h2/(t−A0). Both components live on the same
receiving plane and use the same actual original weights. -/
theorem paired_monomial_reciprocal_action1550 {a b c r:ℕ}
    (t w:Fin r→ℂ) (e1 e2 h1 h2:Fin a→ℂ)
    (x p:Fin r→Fin a→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ)
    (i:Fin r) (u:ℕ) (A:ℂ)
    (hA:∀j,t j≠A)
    (hi:∀h,x i h=e1 h+t i*e2 h)
    (hx:∀j,w j≠0→∀h,x j h=e1 h+t j*e2 h)
    (ht:∀j,j≠i→w j≠0→t j≠t i)
    (hY:∀v,∑j,w j*y j v=0)
    (hpi:∀h,p i h=t i^u*h1 h-(t i-A)⁻¹*h2 h)
    (hp:∀j,w j≠0→∀h,p j h=t j^u*h1 h-(t j-A)⁻¹*h2 h) :
    let d:=evenDivisorDependency1225 t w e2 y z i
    let U (v:Fin b):ℂ:=∑ j,(t j-A)⁻¹*w j*y j v
    let T (v:Fin b):ℂ:=∑ j,evenDivisorCompletedPower1302 t i j u*w j*y j v
    (tangentMatrix x y z).mulVec d=0 ∧
    (tangentMatrix (fun j h=>x j h+p j h) y z-tangentMatrix x y z).mulVec d=
      fun (h,v,k)=>
        (h1 h*(T v-evenDivisorCompletedPower1302 t i i u*w i*y i v)+
        h2 h*((t i-A)⁻¹*U v-(t i-A)⁻¹*(t i-A)⁻¹*w i*y i v))*z i k := by
  classical
  dsimp only
  let d:=evenDivisorDependency1225 t w e2 y z i
  have hM:(tangentMatrix x y z).mulVec d=0 := by
    funext ⟨h,v,k⟩
    simpa only [zero_mul,add_zero,Pi.zero_apply,d] using
      even_divisor_literal_first_coefficient1225 t w e1 e2 x p y z i hi hx ht hY 0 h v k
  refine ⟨hM,?_⟩
  rw [Matrix.sub_mulVec,hM,sub_zero]
  funext ⟨h,v,k⟩
  have heq:=even_divisor_literal_first_coefficient1225 t w e1 e2 x p y z i hi hx ht hY 1 h v k
  simp only [one_mul] at heq
  rw [heq]
  have hs : (∑ j,evenDivisorDifferenceWeight1225 t w i j*(p j h-p i h)*y j v)=
      (∑ j,evenDivisorDifferenceWeight1225 t w i j*(t j^u*h1 h-t i^u*h1 h)*y j v)+
      (∑ j,evenDivisorDifferenceWeight1225 t w i j*
        (-(t j-A)⁻¹*h2 h-(-(t i-A)⁻¹*h2 h))*y j v) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hw:w j=0
    · simp [evenDivisorDifferenceWeight1225,hw]
    · rw [hp j hw h,hpi h]
      ring
  rw [hs,even_divisor_power_weight1302 t w (fun j=>y j v) i u (h1 h) ht,
      paired_reciprocal_weight1550 t w (fun j=>y j v) i A (h2 h) hA ht]
  have hU:(∑j,(t j-A)⁻¹*(t i-A)⁻¹*w j*y j v) =
      (t i-A)⁻¹*(∑j,(t j-A)⁻¹*w j*y j v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hU]

#print axioms paired_reciprocal_weight1550
#print axioms paired_monomial_reciprocal_action1550
end
end RectangularH3.Four.V24
