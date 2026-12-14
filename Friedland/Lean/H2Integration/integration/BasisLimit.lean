import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic

/-! At the boundary, every low group has one marked nonzero node.
The other nodes are allowed to coincide with zero at the limit.
Only the one basis polynomial at the marked node is used. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Polynomial Lagrange Filter
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400

def coeffAtZero (p:ℂ→ℂ[X]) : Prop :=
  ∀ k,ContinuousAt (fun t => (p t).coeff k) 0

theorem coeff_product (p q:ℂ→ℂ[X]) (hp:coeffAtZero p) (hq:coeffAtZero q) :
    coeffAtZero (fun t => p t*q t) := by
  intro k
  simp only [coeff_mul]
  apply tendsto_finsetSum
  intro i _
  exact (hp i.1).mul (hq i.2)

theorem coeff_C_cont (z:ℂ→ℂ) (hz:ContinuousAt z 0) :
    coeffAtZero (fun t => C (z t)) := by
  intro k
  by_cases h:k=0
  · simpa [h] using hz
  · simp only [coeff_C,if_neg h]
    exact continuousAt_const

theorem coeff_linear_cont (z:ℂ→ℂ) (hz:ContinuousAt z 0) :
    coeffAtZero (fun t => X-C (z t)) := by
  intro k
  simp only [coeff_sub]
  exact continuousAt_const.sub (coeff_C_cont z hz k)

variable {I:Type} [DecidableEq I]
theorem coeff_basis_cont (s:Finset I) (x:ℂ→I→ℂ) (i:I)
    (hc:∀ j,ContinuousAt (fun t => x t j) 0)
    (hn:∀ j,j≠i → x 0 i≠x 0 j) :
    coeffAtZero (fun t => Lagrange.basis s (x t) i) := by
  unfold Lagrange.basis
  suffices ∀ u:Finset I,i∉u → coeffAtZero
      (fun t => ∏ j ∈ u,basisDivisor (x t i) (x t j)) from
    this _ (Finset.notMem_erase _ _)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro _ k
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | insert j u hj ih =>
    intro hi
    have hne:j≠i:=by rintro rfl;exact hi (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hj]
    refine coeff_product _ _ ?_ (ih (fun e => hi (Finset.mem_insert_of_mem e)))
    unfold basisDivisor
    exact coeff_product _ _
      (coeff_C_cont _ (((hc i).sub (hc j)).inv₀ (sub_ne_zero.mpr (hn j hne))))
      (coeff_linear_cont _ (hc j))

theorem basis_at_zero {n:ℕ} (x:Fin (n+1)→ℂ) (hx:∀ j,j≠0 → x j=0) :
    Lagrange.basis Finset.univ x 0=C ((x 0)⁻¹^n)*X^n := by
  have h : Lagrange.basis Finset.univ x 0 =
      ∏ _j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0,C ((x 0)⁻¹)*X:=by
    apply Finset.prod_congr rfl
    intro j hj
    rw [basisDivisor,hx j (Finset.mem_erase.mp hj).1,sub_zero,map_zero,sub_zero]
  rw [h,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,mul_pow,map_pow]

theorem basis_low_limit (d:ℕ) (x:Fin (3*d+1)→ℂ) (hx:∀ j,j≠0 → x j=0) (z:ℂ) :
    (∑ k:Fin (d+1),(-1:ℂ)^k.val*z^(3*k.rev.val)*
      (Lagrange.basis Finset.univ x 0).coeff (3*k.val)) =
      (-1:ℂ)^d*(x 0)⁻¹^(3*d) := by
  rw [basis_at_zero x hx,Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro i _ hi
    have h:3*i.val≠3*d:=by
      have hn:i.val≠d:=fun e => hi (Fin.ext e)
      omega
    simp [h]
  · simp
#print axioms coeff_basis_cont
#print axioms basis_low_limit
end
end ResearchVerification.Friedland.RectH2.CommonFloor
