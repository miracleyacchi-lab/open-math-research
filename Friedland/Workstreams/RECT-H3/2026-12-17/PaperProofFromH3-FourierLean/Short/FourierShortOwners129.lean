import FourierShortConics129

/-! The two main marks killed in the same column are literally independent.
A single ordinary owner is likewise not zero despite its zero image. -/
namespace RectangularH3.FortyEight.FourierShort
noncomputable section
variable {K H : Type*} [Field K] [DecidableEq H]

theorem two_distinct_owner_coefficients (lam eta c d : K)
    (hl : lam ≠ 0) (he : eta ≠ 0) (he' : eta ≠ 1)
    (h : c • b lam + d • a eta = 0) :
    c = 0 ∧ d = 0 := by
  have hb := congrFun h 1
  have ha := congrFun h 3
  change c * lam + d * 0 = 0 at hb
  change c * 0 + d * (eta^2-eta) = 0 at ha
  simp only [mul_zero,add_zero,zero_add] at hb ha
  have hee : eta^2-eta ≠ 0 := by
    rw [show eta^2-eta = eta*(eta-1) by ring]
    exact mul_ne_zero he (sub_ne_zero.mpr he')
  exact ⟨(mul_eq_zero.mp hb).resolve_right hl,
    (mul_eq_zero.mp ha).resolve_right hee⟩

theorem ordinary_owner_nonzero (h : H) (alpha lam : K) :
    ordMark h alpha lam ≠ 0 := by
  intro hzero
  have h1 := congrFun (congrArg Prod.snd hzero) h
  simp [ordMark] at h1

theorem ordinary_owner_killed (u lam alpha : K) (h : H) :
    ownQ u lam alpha h (ordMark h alpha lam) = 0 := by
  rw [ownQ_ordinary_own, sub_self, Pi.single_zero]
  rfl

#print axioms two_distinct_owner_coefficients
#print axioms ordinary_owner_nonzero
#print axioms ordinary_owner_killed
end
end RectangularH3.FortyEight.FourierShort
