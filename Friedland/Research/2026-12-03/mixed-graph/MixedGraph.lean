import Mathlib

/-! Uncompiled helper lemmas, not the official Friedland statement. -/
namespace FriedlandMixedGraph

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A blocked anchor follows from the donor's own contraction constraint. -/
theorem blocked_anchor (H : V →ₗ[K] W →ₗ[K] K)
    (x u : V) (y : W) (e : K) (h : H (x + e • u) y = 0) :
    H x y = -(e * H u y) := by
  simp only [map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination h

/-- Another donor based on that anchor has the normalized difference direction. -/
theorem normalized_blocked_donor (H : V →ₗ[K] W →ₗ[K] K)
    (x u v : V) (y : W) (e : K) (h : H (x + e • u) y = 0) :
    H (x + e • v) y = e * (H v y - H u y) := by
  have hx := blocked_anchor H x u y e h
  simp only [map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hx]
  ring

def raw (a b r m : ℤ) : ℤ := (a-m)*(b-m)-(r-m)

theorem star_deficits (a b : ℤ) :
    raw a b ((a-3)*(b-3)-2) 2 = a+b-1 ∧
    raw a b ((a-3)*(b-3)-2) 3 = 5 := by
  unfold raw
  constructor <;> ring

theorem cycle_deficits (a b : ℤ) :
    raw a b ((a-3)*(b-3)-1) 2 = a+b-2 ∧
    raw a b ((a-3)*(b-3)-1) 3 = 4 := by
  unfold raw
  constructor <;> ring

theorem star_family (l : ℤ) :
    ((3*l+4)-3)*((l+1)*(9*l+5)-3)-2 =
      l*(3*((3*l+4)+(l+1)*(9*l+5)-2)-1) := by ring

theorem cycle_family (l : ℤ) :
    ((3*l+4)-3)*((l+1)*(9*l+4)-3)-1 =
      l*(3*((3*l+4)+(l+1)*(9*l+4)-2)-2) := by ring

theorem cycle_mark_budget (l u : ℤ) :
    2*(2*l)+3*(4*u*l) = l*(3*(4*u+2)-2) := by ring

theorem star_mark_budget (l u : ℤ) :
    2*l+3*(4*u*l) = l*(3*(4*u+1)-1) := by ring

theorem perfect_from_budget (a b s l k r c : ℤ)
    (hs : s = a+b-2) (hr : r = l*k) (hc : c = l*s)
    (hD : a*b = (l+1)*k) :
    r*(a+b+c-2) = a*b*c := by
  rw [hr, hc, hD]
  have hab : a + b = s + 2 := by linarith
  rw [hab]
  ring

end FriedlandMixedGraph
