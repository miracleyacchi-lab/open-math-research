import EvenDivisorPaperPhysical1302
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- The *initial* e polynomial basis positions alone can express every
monomial of degree below e; the later marked rows are not used. This is
§6.15's ordinary-row coefficient choice on the actual selected t_i. -/
theorem paperP_power_combo1405 {m:ℕ} (t:Fin m→ℂ) (n:ℕ) (hn:n<m) :
    ∃ c:Fin (n+1)→ℂ, ∀i:Fin m,
      ∑ s,c s*paperP1302 t s.val (t i)=t i^n := by
  induction n with
  | zero =>
    refine ⟨fun _=>1,?_⟩
    intro i
    simp [paperP_zero1302]
  | succ n ih =>
    obtain ⟨c,hc⟩:=ih (by omega)
    let c₀:ℂ:= -(∑ s:Fin (n+1),c s*(paperH1302 t).coeff (m-(s.val+1)))
    refine ⟨Fin.cons c₀ c,?_⟩
    intro i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,paperP_zero1302,mul_one,Fin.val_succ]
    have hstep : (∑ s:Fin (n+1),c s*paperP1302 t (s.val+1) (t i)) =
        (t i)*(∑ s:Fin (n+1),c s*paperP1302 t s.val (t i)) +
        ∑ s:Fin (n+1),c s*(paperH1302 t).coeff (m-(s.val+1)) := by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [paperP_step1302 t s.val (by have:=s.isLt;omega)]
      ring
    rw [hstep,hc i,pow_succ]
    unfold c₀
    ring

theorem paperP_initial_power_combo1405 {m e:ℕ} (t:Fin m→ℂ) (he:e≤m) (n:Fin e) :
    ∃ c:Fin e→ℂ, ∀i:Fin m,
      ∑ s,c s*paperP1302 t s.val (t i)=t i^n.val := by
  obtain ⟨c,hc⟩:=paperP_power_combo1405 t n.val (by have:=n.isLt;omega)
  let J:Fin (n.val+1)↪Fin e:=Fin.castLEEmb (by have:=n.isLt;omega)
  refine ⟨Function.extend J c (fun _=>0),?_⟩
  intro i
  rw [paper_extend_sum1302 J c (fun s=>paperP1302 t s.val (t i))]
  exact hc i

/-- Actual coefficients in the first e positions for an arbitrary
vector polynomial of width e. No marked-row terms are spent here. -/
theorem paperP_initial_vector_combo1405 {m e k:ℕ}
    (t:Fin m→ℂ) (he:e≤m) (V:Fin e→Fin k→ℂ) :
    ∃ C:Fin e→Fin k→ℂ, ∀i:Fin m,∀r:Fin k,
      ∑ s,C s r*paperP1302 t s.val (t i)=∑ h,t i^h.val*V h r := by
  classical
  choose c hc using fun h:Fin e=>paperP_initial_power_combo1405 t he h
  refine ⟨fun s r=>∑ h,c h s*V h r,?_⟩
  intro i r
  calc
    _ = ∑ h,(∑ s,c h s*paperP1302 t s.val (t i))*V h r := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by simp_rw [hc _ i]

#print axioms paperP_initial_vector_combo1405
end
end RectangularH3.Four.V24
