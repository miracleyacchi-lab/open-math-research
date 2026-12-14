import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-! The partial fractions used in the low-group branch. Column scaling
by the common nodal polynomial is legitimate away from the chosen poles.
No independence of the separate right responses is assumed. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Polynomial Lagrange
noncomputable section
set_option maxHeartbeats 1300000
variable {F:Type} [Field F] {m:ℕ}

def fractionWeight (lam:Fin (m+1)→F) (c:Fin (m+1)→F) (t:Fin (m+1)) :=
  (∑ k,c k*lam t^k.val)*nodalWeight Finset.univ lam t

theorem cauchy_power (lam:Fin (m+1)→F) (hi:Function.Injective lam)
    (z:F) (hz:∀ i,z≠lam i) (k:Fin (m+1)) :
    z^k.val = ∑ t:Fin (m+1),lam t^k.val *
      ((nodal Finset.univ lam).eval z * (nodalWeight Finset.univ lam t * (z-lam t)⁻¹)) := by
  have hd:(X^k.val : Polynomial F).degree < (Finset.univ:Finset (Fin (m+1))).card:=by
    rw [degree_X_pow,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast k.isLt
  have h:=congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hi.injOn hd)
  rw [eval_pow,eval_X,interpolate_apply,Polynomial.eval_finsetSum] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro i hu
  rw [eval_mul,eval_C,eval_pow,eval_X,eval_basis_not_at_node hu (hz i)]

theorem cauchy_expansion (lam:Fin (m+1)→F) (hi:Function.Injective lam)
    (z:F) (hz:∀ i,z≠lam i) (c:Fin (m+1)→F) :
    (∑ t,fractionWeight lam c t*(z-lam t)⁻¹)*(nodal Finset.univ lam).eval z =
      ∑ k,c k*z^k.val := by
  simp only [fractionWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [cauchy_power lam hi z hz k,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem cauchy_table {U V L J:Type} (lam:Fin (m+1)→F) (hi:Function.Injective lam)
    (x:L→F) (hx:∀ l t,x l≠lam t)
    (C:Fin (m+1)→U→V→F) (R:J→L→F) :
    ∃ (M:Fin (m+1)→U→V→F) (s:L→F), (∀ l,s l≠0) ∧
      ∀ o i j l,(∑ t,M t o i*(R j l/(x l-lam t)))*s l =
        ∑ k,C k o i*(R j l*x l^k.val) := by
  refine ⟨fun t o i => fractionWeight lam (fun k => C k o i) t,
    fun l => (nodal Finset.univ lam).eval (x l),
    fun l => eval_nodal_not_at_node (fun i _ => hx l i),?_⟩
  intro o i j l
  have h:=congrArg (fun w:F => R j l*w) (cauchy_expansion lam hi (x l) (hx l) (fun k => C k o i))
  simp only [Finset.sum_mul,Finset.mul_sum] at h ⊢
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro t _
    rw [div_eq_mul_inv]
    ring
  · apply Finset.sum_congr rfl
    intro t _
    ring
#print axioms cauchy_power
#print axioms cauchy_expansion
#print axioms cauchy_table
end
end ResearchVerification.Friedland.RectH2.CommonFloor
