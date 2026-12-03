import Mathlib

namespace ResearchVerification

/-- The kernel equations of the three-block Koszul witness. -/
theorem koszulCyclicBlockInjective {K ι : Type*} [Field K]
    (σ : Equiv.Perm ι) (d u v w : ι → K)
    (hd : ∀ i, d i ≠ d (σ i))
    (hv : ∀ i, v i = d i * u i)
    (hw : ∀ i, w i = u (σ i))
    (hc : ∀ i, d i * w i = v (σ i)) :
    (∀ i, u i = 0) ∧ (∀ i, v i = 0) ∧ (∀ i, w i = 0) := by
  have hu' (i : ι) : u (σ i) = 0 := by
    have hh := hc i
    rw [hw i, hv (σ i)] at hh
    have hz : (d i - d (σ i)) * u (σ i) = 0 := by
      rw [sub_mul, hh, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hd i))
  have hu (i : ι) : u i = 0 := by
    simpa using hu' (σ.symm i)
  exact ⟨hu, fun i => by rw [hv i, hu i, mul_zero],
    fun i => by rw [hw i, hu]⟩

/-- At the prescribed marked budget, the odd-square flattening has one missing dimension. -/
theorem oddMarkedFlatteningBudget (k : ℕ) :
    2 * ((6*k+1) + 3*k) + 1 = 3 * (6*k+1) := by
  omega

/-- The smaller local block has a total dimension budget of exactly 6k dummies. -/
theorem oddMarkedComplementBudget (k : ℤ) :
    (3*k)*(k-1) + (3*k)*(3*k+1) = (2*k)*(6*k) := by
  ring

/-- Floor-side capacity for balanced equal Cauchy groups. -/
theorem cauchyGroupFloor {g s n q m : ℤ} (hg : 0 < g)
    (hn : g * (n-1) < s) (hq : g * (q*m) ≤ (g-1)*s) :
    q*m ≤ s-n := by
  by_contra! h
  have hh : s-n+1 ≤ q*m := by omega
  have hh' := mul_le_mul_of_nonneg_left hh (le_of_lt hg)
  nlinarith only [hn, hq, hh']

/-- Ceiling-side capacity for balanced equal Cauchy groups. -/
theorem cauchyGroupCeiling {g s n q m : ℤ} (hg : 0 < g)
    (hn : s < g * (n+1)) (hq : (g-1)*s ≤ g * (q*m)) :
    s-n ≤ q*m := by
  by_contra! h
  have hh : q*m ≤ s-n-1 := by omega
  have hh' := mul_le_mul_of_nonneg_left hh (le_of_lt hg)
  nlinarith only [hn, hq, hh']

/-- An undirected path is represented by a path for a symmetric edge predicate. -/
inductive FourierEdgePath {ι : Type*} (E : ι → ι → Prop) : ι → ι → Prop
  | refl (i : ι) : FourierEdgePath E i i
  | step {i j k : ι} : FourierEdgePath E i j → E j k → FourierEdgePath E i k

/-- Vanishing on the root and all edge differences implies vanishing on its component. -/
theorem fourierEdgePathZero {K ι : Type*} [AddGroup K]
    {E : ι → ι → Prop} (f : ι → K) {i j : ι}
    (hp : FourierEdgePath E i j) (h0 : f i = 0)
    (he : ∀ a b, E a b → f a - f b = 0) : f j = 0 := by
  induction hp with
  | refl => exact h0
  | step _ hab ih =>
      have hab' := sub_eq_zero.mp (he _ _ hab)
      exact hab'.symm.trans ih

end ResearchVerification

#print axioms ResearchVerification.koszulCyclicBlockInjective
#print axioms ResearchVerification.oddMarkedFlatteningBudget
#print axioms ResearchVerification.oddMarkedComplementBudget
#print axioms ResearchVerification.cauchyGroupFloor
#print axioms ResearchVerification.cauchyGroupCeiling
#print axioms ResearchVerification.fourierEdgePathZero
