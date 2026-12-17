import SecondReserveDegree91
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Module.LinearMap.Basic

namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

abbrev CoeffGrid91 (p q : Nat) := Fin (p+1) × Fin (q+1)

noncomputable def coeffProduct91 (p q : Nat) (f g : K[X]) : CoeffGrid91 p q → K :=
  fun ij => f.coeff ij.1.val * g.coeff ij.2.val

noncomputable def evalGrid91 {p q : Nat} (s t : K) : (CoeffGrid91 p q → K) →ₗ[K] K where
  toFun c := ∑ ij, c ij * (s^ij.1.val * t^ij.2.val)
  map_add' u v := by
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply]

theorem eval_coeff_product91 (p q : Nat) (f g : K[X])
    (hf : f.natDegree ≤ p) (hg : g.natDegree ≤ q) (s t : K) :
    evalGrid91 s t (coeffProduct91 p q f g) = f.eval s * g.eval t := by
  change (∑ ij : CoeffGrid91 p q, f.coeff ij.1.val * g.coeff ij.2.val * (s^ij.1.val * t^ij.2.val)) = _
  rw [f.eval_eq_sum_range' (Nat.lt_succ_of_le hf),g.eval_eq_sum_range' (Nat.lt_succ_of_le hg),
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

noncomputable def diagonalEval91 [DecidableEq K] (R : Finset K) (p q : Nat) :
    (CoeffGrid91 p q → K) →ₗ[K] (↥R → K) where
  toFun c u := evalGrid91 u.val u.val c
  map_add' a b := funext fun u => (evalGrid91 u.val u.val).map_add a b
  map_smul' a b := funext fun u => (evalGrid91 u.val u.val).map_smul a b

/-- Retained equations are independent using the very same fresh-root
products, now taken at retained nodes to make a right inverse. -/
theorem diagonal_onto91 [DecidableEq K] (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) :
    Function.Surjective (diagonalEval91 R I.card J.card) := by
  classical
  let v (u : ↥R) := coeffProduct91 I.card J.card (extraLeft91 I u r) (extraRight91 I J u r)
  let L := diagonalEval91 R I.card J.card
  have hdet (u t : ↥R) : L (v u) t ≠ 0 ↔ t=u := by
    change evalGrid91 (t : K) (t : K) (v u) ≠ 0 ↔ t=u
    dsimp only [v]
    obtain ⟨hf,hg⟩ := extra_degrees91 I J (hR u.property) (r:=r)
    rw [eval_coeff_product91 _ _ _ _ hf hg,
      extra_detect91 I J hIJ r u t hr (hR u.property) (hR t.property)]
    exact ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩
  intro target
  refine ⟨∑ u : ↥R, (target u / L (v u) u) • v u,?_⟩
  funext t
  change (L (∑ u : ↥R, (target u / L (v u) u) • v u)) t = target t
  rw [map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single t]
  · exact div_mul_cancel₀ _ ((hdet t t).2 rfl)
  · intro u _ hu
    have hz : L (v u) t = 0 := by
      by_contra hn
      exact hu ((hdet u t).1 hn).symm
    rw [hz,mul_zero]
  · simp

#print axioms eval_coeff_product91
#print axioms diagonal_onto91
end RectangularH3.SecondReserve90
