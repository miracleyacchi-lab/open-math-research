import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite-dimensional Bézout test for one actual endpoint map.
The two multiplier bounds are the opposite polynomial degrees. -/
namespace RectangularH3.FortyEight.SmallWide
open Polynomial Module

variable {R : Type*} [CommRing R]

theorem higherMulDegree209 {m n : ℕ} {u p : Polynomial R}
    (hu : u ∈ degreeLT R m) (hp : p.degree ≤ n) : u*p ∈ degreeLT R (m+n) := by
  by_cases h : u=0
  · simp [h]
  have hU : u.natDegree < m := (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp hu)
  have hP : p.natDegree ≤ n := natDegree_le_of_degree_le hp
  apply mem_degreeLT.mpr
  have hb : (u*p).natDegree < m+n := by
    have hmul := natDegree_mul_le (p := u) (q := p)
    omega
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hb)

noncomputable def higherBezoutMap209 {m n : ℕ} (p q : Polynomial R) (hp : p.degree≤n) (hq : q.degree≤m) :
    (degreeLT R m × degreeLT R n) →ₗ[R] degreeLT R (m+n) where
  toFun z := ⟨z.1.val*p+z.2.val*q, (degreeLT R (m+n)).add_mem
    (higherMulDegree209 z.1.property hp)
    (by simpa only [Nat.add_comm] using higherMulDegree209 z.2.property hq)⟩
  map_add' u v := by
    apply Subtype.ext
    change ((u.1.val+v.1.val)*p+(u.2.val+v.2.val)*q) =
      (u.1.val*p+u.2.val*q)+(v.1.val*p+v.2.val*q)
    simp only [add_mul,add_add_add_comm]
  map_smul' z u := by
    apply Subtype.ext
    change (z • u.1.val)*p+(z • u.2.val)*q = z • (u.1.val*p+u.2.val*q)
    rw [smul_mul_assoc,smul_mul_assoc,smul_add]

variable {K : Type*} [Field K]

theorem higherBezout_injective209 {m n : ℕ} {p q : Polynomial K}
    (hp : p.degree=(n:WithBot ℕ)) (hq : q.degree≤m) (hcop : IsCoprime p q) :
    Function.Injective (higherBezoutMap209 p q hp.le hq) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  have h : z.1.val*p+z.2.val*q=0 := congrArg Subtype.val hz
  have hd : p ∣ z.2.val*q := by
    refine ⟨-z.1.val,?_⟩
    calc
      z.2.val*q = -(z.1.val*p) := eq_neg_of_add_eq_zero_right h
      _ = p * (-z.1.val) := by simp [mul_comm]
  have h₂ : z.2.val=0 := eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hd)
    (hp ▸ mem_degreeLT.mp z.2.property)
  have hp0 : p ≠ 0 := by
    intro he
    simp [he] at hp
  have h₁ : z.1.val=0 := (mul_eq_zero.mp (by simpa [h₂] using h)).resolve_right hp0
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

#print axioms higherBezout_injective209
end RectangularH3.FortyEight.SmallWide
