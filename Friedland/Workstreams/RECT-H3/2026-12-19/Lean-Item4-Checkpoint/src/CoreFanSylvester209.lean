import CoreFanBezout209
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic

/-! The square matrix of the bounded Bézout map.  It is defined by
literal coefficient columns over any commutative coefficient ring,
so specialization of a polynomial matrix requires no new rank proof. -/
namespace RectangularH3.FortyEight.SmallWide
open Polynomial Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]

noncomputable def higherSylvester209 (m n : ℕ) (p q : Polynomial R) : Matrix (Fin (m+n)) (Fin (m+n)) R :=
  Matrix.of fun i j => match (@finSumFinEquiv m n).symm j with
  | .inl u => ((X^u.val)*p).coeff i.val
  | .inr v => ((X^v.val)*q).coeff i.val

noncomputable def higherUnpack209 (m n : ℕ) (x : Fin (m+n) → R) : degreeLT R m × degreeLT R n :=
  ((degreeLTEquiv R m).symm (fun j => x ((@finSumFinEquiv m n) (.inl j))),
    (degreeLTEquiv R n).symm (fun j => x ((@finSumFinEquiv m n) (.inr j))))

theorem higherUnpack_injective209 (m n : ℕ) :
    Function.Injective (higherUnpack209 (R:=R) m n) := by
  intro x y h
  have h₁ := (degreeLTEquiv R m).symm.injective (congrArg Prod.fst h)
  have h₂ := (degreeLTEquiv R n).symm.injective (congrArg Prod.snd h)
  funext j
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv m n).surjective j
  cases i with
  | inl i => exact congrFun h₁ i
  | inr i => exact congrFun h₂ i

theorem higherSylvester_mulVec209 {m n : ℕ} {p q : Polynomial R}
    (hp : p.degree≤n) (hq : q.degree≤m) (x : Fin (m+n) → R) :
    (higherSylvester209 m n p q).mulVec x =
      degreeLTEquiv R (m+n) (higherBezoutMap209 p q hp hq (higherUnpack209 m n x)) := by
  classical
  funext i
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (@finSumFinEquiv m n),Fintype.sum_sum_type]
  simp only [higherSylvester209, Matrix.of_apply, Equiv.symm_apply_apply]
  change _ = ((∑ j : Fin m, monomial j.val (x ((@finSumFinEquiv m n) (.inl j))))*p+
      (∑ j : Fin n, monomial j.val (x ((@finSumFinEquiv m n) (.inr j))))*q).coeff i.val
  simp only [Finset.sum_mul, coeff_add, finsetSum_coeff, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul]
  congr 1
  all_goals exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem higherSylvester_map209 {S : Type*} [CommRing S] (f : R →+* S)
    (m n : ℕ) (p q : Polynomial R) :
    (higherSylvester209 m n p q).map f = higherSylvester209 m n (p.map f) (q.map f) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,higherSylvester209,Matrix.of_apply]
  rcases (@finSumFinEquiv m n).symm j with u|v <;>
    simp [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow]

variable {K : Type*} [Field K]

theorem higherSylvester_det_ne209 {m n : ℕ} {p q : Polynomial K}
    (hp : p.degree=(n:WithBot ℕ)) (hq : q.degree≤m) (hcop : IsCoprime p q) :
    (higherSylvester209 m n p q).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [higherSylvester_mulVec209 hp.le hq, higherSylvester_mulVec209 hp.le hq] at h
  exact higherUnpack_injective209 m n
    (higherBezout_injective209 hp hq hcop ((degreeLTEquiv K (m+n)).injective h))

theorem higherSylvester_bezout209 {m n : ℕ} {p q : Polynomial K}
    (hp : p.degree≤n) (hq : q.degree≤m) (hmn : 0<m+n)
    (hdet : (higherSylvester209 m n p q).det ≠ 0) :
    ∃ u v : Polynomial K, u*p+v*q=1 := by
  have h := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  let one : degreeLT K (m+n) := ⟨1,mem_degreeLT.mpr (by
    rw [degree_one]
    exact WithBot.coe_lt_coe.mpr hmn)⟩
  obtain ⟨x,hx⟩ := h (degreeLTEquiv K (m+n) one)
  rw [higherSylvester_mulVec209 hp hq] at hx
  have hz := (degreeLTEquiv K (m+n)).injective hx
  exact ⟨(higherUnpack209 m n x).1.val,(higherUnpack209 m n x).2.val,congrArg Subtype.val hz⟩

#print axioms higherSylvester_det_ne209
#print axioms higherSylvester_bezout209
end RectangularH3.FortyEight.SmallWide
