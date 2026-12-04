import Mathlib

namespace ResearchVerification.Friedland

/-- A new column block contributes one normal parameter per source. -/
theorem commonRowColumnGrowth (a b r t n : ℤ) :
    (a-t)*(b+n-t)-(r+n*(a-t)-1-t) = (a-t)*(b-t)-(r-t)+1 := by
  ring

/-- Adding q row directions and one dimension in each of q sources
preserves the maximal-rank budget. -/
theorem commonRowMinGrowth (q d h : ℤ) :
    min (q*(d+1)) (h+q) = min (q*d) h + q := by
  rw [mul_add, mul_one]
  by_cases H : q*d ≤ h
  · rw [min_eq_left (by omega : q*d+q ≤ h+q), min_eq_left H]
  · rw [min_eq_right (by omega : h+q ≤ q*d+q), min_eq_right (by omega : h ≤ q*d)]

/-- Quotienting a full d-dimensional correction image. -/
theorem commonRowCorrectionBudget (q d h : ℤ) :
    min ((q+1)*d) h-d = min (q*d) (h-d) := by
  rw [add_mul, one_mul]
  by_cases H : q*d ≤ h-d
  · rw [min_eq_left (by omega : q*d+d ≤ h), min_eq_left H]
    omega
  · rw [min_eq_right (by omega : h ≤ q*d+d), min_eq_right (by omega : h-d ≤ q*d)]

/-- Abstract product step for a split injective evaluation. -/
theorem commonRowProductInjective {A B C D : Type*} {f : A → B} {g : C → D}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fun p : A × C => (f p.1, g p.2)) := by
  intro x y h
  apply Prod.ext
  · exact hf (congrArg Prod.fst h)
  · exact hg (congrArg Prod.snd h)

/-- Abstract product step for a split surjective evaluation. -/
theorem commonRowProductSurjective {A B C D : Type*} {f : A → B} {g : C → D}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (fun p : A × C => (f p.1, g p.2)) := by
  rintro ⟨b,d⟩
  obtain ⟨a,ha⟩ := hf b
  obtain ⟨c,hc⟩ := hg d
  exact ⟨(a,c), by simp [ha,hc]⟩

/-- Residual budget identity for a multi-source first phase. -/
theorem commonRowResidualBudget (c q d h s delta : ℤ)
    (H : delta = 2*c + q*h - c*d) :
    (c-(s+1)*q)*d-2*c = q*(h-(s+1)*d)-delta := by
  rw [H]
  ring

#print axioms commonRowColumnGrowth
#print axioms commonRowMinGrowth
#print axioms commonRowCorrectionBudget
#print axioms commonRowProductInjective
#print axioms commonRowProductSurjective
#print axioms commonRowResidualBudget
end ResearchVerification.Friedland
