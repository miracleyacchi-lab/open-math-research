import Mathlib

namespace ResearchVerification

/-- A finite family of rows with explicit dual vectors separates coefficients on its support. -/
theorem columnGrowthRecover {K I B : Type*} [Field K] [Fintype I] [Fintype B]
    [DecidableEq I] (v : I → B → K) (f : I → K) (S : Finset I)
    (hz : ∀ i, i ∉ S → f i = 0)
    (hd : ∀ i ∈ S, ∃ w : B → K, ∀ j ∈ S,
      (∑ b, v j b * w b) = if j = i then 1 else 0)
    (h : ∀ b, (∑ j, f j * v j b) = 0) : ∀ i, f i = 0 := by
  classical
  intro i
  by_cases hi : i ∈ S
  · obtain ⟨w, hw⟩ := hd i hi
    have h0 : (∑ b, (∑ j, f j * v j b) * w b) = 0 := by
      simp [h]
    have h1 : (∑ b, (∑ j, f j * v j b) * w b) =
        ∑ j, f j * (∑ b, v j b * w b) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1] at h0
    have h2 : (∑ j, f j * (∑ b, v j b * w b)) =
        ∑ j, if j = i then f j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [hw i hi]
      · by_cases hj : j ∈ S
        · simp [hw j hj, hji]
        · rw [hz j hj]
          simp
    rw [h2] at h0
    simpa using h0
  · exact hz i hi

/-- The two full-spark tests in the column-growth block imply vanishing of all coefficients.
The hypotheses refer only to the separate row and evaluation matrices. -/
theorem columnGrowthSeparation {K I J B T : Type*} [Field K]
    [Fintype I] [Fintype B] [Fintype T] [DecidableEq I]
    (S : J → Finset I) (u : J → I → K) (v : I → B → K)
    (z : J → T → K) (C : I → T → K)
    (hu0 : ∀ j i, i ∉ S j → u j i = 0)
    (hu1 : ∀ j i, i ∈ S j → u j i ≠ 0)
    (hv : ∀ j i, i ∈ S j → ∃ w : B → K, ∀ l ∈ S j,
      (∑ b, v l b * w b) = if l = i then 1 else 0)
    (he : ∀ i (f : T → K),
      (∀ j, i ∈ S j → (∑ t, f t * z j t) = 0) → ∀ t, f t = 0)
    (h : ∀ j b, (∑ i, (u j i * (∑ t, C i t * z j t)) * v i b) = 0) :
    ∀ i t, C i t = 0 := by
  intro i
  apply he i (C i)
  intro j hj
  have hz : ∀ l, l ∉ S j → u j l * (∑ t, C l t * z j t) = 0 := by
    intro l hl
    rw [hu0 j l hl, zero_mul]
  have hh := columnGrowthRecover v (fun l => u j l * (∑ t, C l t * z j t))
    (S j) hz (hv j) (h j) i
  exact (mul_eq_zero.mp hh).resolve_left (hu1 j i hj)

/-- Accounting for an added width t with p marked points. -/
theorem columnGrowthBudget (a b p t R D : ℤ)
    (h : t * (a*b-R) = p*(a+b-2)+D) :
    t * (a*(b+t)-(R+a*t-p)) = p*(a+(b+t)-2)+D := by
  nlinarith

end ResearchVerification
