import EvenDivisorPaperPhysical1302
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The exact coefficient-vector polynomial V(T)=Σ T^s e_{col(s)}.
The same original column may occur in two cut intervals; no copy is made. -/
def testColumn1405 {k N:ℕ} (col:Fin N→Fin k) (s:Fin N) (r:Fin k) : ℂ :=
  if r=col s then 1 else 0

theorem testColumn_contraction1405 {k l N:ℕ} (col:Fin N→Fin k)
    (t:ℂ) (ζ:Fin l→ℂ) (X:Fin k×Fin l→ℂ) :
    (∑ r:Fin k×Fin l,(∑s:Fin N,t^s.val*testColumn1405 col s r.1)*ζ r.2*X r)=
      dotProduct ζ (fun x=>∑s:Fin N,t^s.val*X (col s,x)) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ∑ r:Fin k,(ζ x*t^s.val)*(if r=col s then X (r,x) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr:r=col s
      · simp only [testColumn1405,if_pos hr,mul_one];ring
      · simp only [testColumn1405,if_neg hr,mul_zero,zero_mul]
    _ = _ := by rw [←Finset.mul_sum];simp [mul_assoc]

/-- Zero padding of the two ordinary polynomials to the same first e
basis positions; evaluation of the original width is unchanged. -/
def paddedTestColumn1405 {k e N:ℕ} (h:N≤e) (col:Fin N→Fin k) : Fin e→Fin k→ℂ :=
  Function.extend (Fin.castLEEmb h) (testColumn1405 col) (fun _ _=>0)

theorem paddedTestColumn_eval1405 {k e N:ℕ} (h:N≤e) (col:Fin N→Fin k)
    (t:ℂ) (r:Fin k) : (∑ s:Fin e,t^s.val*paddedTestColumn1405 h col s r)=
      ∑ s:Fin N,t^s.val*testColumn1405 col s r := by
  classical
  let J:Fin N↪Fin e:=Fin.castLEEmb h
  have hf (s:Fin e) : paddedTestColumn1405 h col s r=Function.extend J (fun a=>testColumn1405 col a r) (fun _=>0) s := by
    by_cases hs:∃a,J a=s
    · obtain ⟨a,rfl⟩:=hs
      rw [show paddedTestColumn1405 h col (J a) r=testColumn1405 col a r by exact congrFun (J.injective.extend_apply _ _ a) r,J.injective.extend_apply]
    · unfold paddedTestColumn1405
      rw [Function.extend_apply' _ _ _ hs,Function.extend_apply' _ _ _ hs]
  simp_rw [hf,mul_comm (t^_)]
  rw [paper_extend_sum1302 J (fun a=>testColumn1405 col a r) (fun s=>t^s.val)]
  apply Finset.sum_congr rfl
  intro s _
  rfl

#print axioms testColumn_contraction1405
#print axioms paddedTestColumn_eval1405
end
end RectangularH3.Four.V24
