import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/- The exact global linearized assembly: local pair directions are tagged by
   their genuine source/receiver blocks. Sum only actual directions and
   reconstruct the full quotient variation on fixed/record/free cells.
   This generic algebra makes no independent-raw-bank assumption. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K S T O E D : Type*} [CommRing K]

/-- A physical rank-one direction is supported only at its tagged
    source/receiver pair whenever its true source and target factors are. -/
theorem physical_outer_supported
    (source : O→S) (receiver : E→T) (tag : D→S×T)
    (u : D→O→K) (v : D→E→K)
    (su : ∀ d o,source o≠(tag d).1 → u d o=0)
    (sv : ∀ d e,receiver e≠(tag d).2 → v d e=0) :
    ∀ d o e,(source o,receiver e)≠tag d → u d o*v d e=0 := by
  intro d o e ne
  by_cases hs:source o=(tag d).1
  · have ht:receiver e≠(tag d).2:=by
      intro ht
      exact ne (Prod.ext hs ht)
    rw [sv d e ht,mul_zero]
  · rw [su d o hs,zero_mul]

section Combine
variable [Fintype D]

/-- Independent local solves assemble into one genuine global coefficient
    for each allowed physical direction. Repeated appearances of a label
    at the same pair will already have been added, not treated as new
    independent directions. No coefficient at another tag can contribute. -/
theorem combine_physical_pair_solutions
    (source : O→S) (receiver : E→T) (tag : D→S×T)
    (C : D→O→E→K) (R : O→E→K)
    (supp : ∀ d o e,(source o,receiver e)≠tag d→C d o e=0)
    (localSolutions : ∀ s t, ∃ l:D→K,∀ o e,source o=s→receiver e=t→
      (∑ d:D,l d*C d o e)=R o e) :
    ∃ l:D→K,∀ o e,(∑ d:D,l d*C d o e)=R o e := by
  classical
  choose co hco using localSolutions
  let l:D→K:=fun d=>co (tag d).1 (tag d).2 d
  refine ⟨l,?_⟩
  intro o e
  calc
    (∑ d:D,l d*C d o e) = ∑ d:D,co (source o) (receiver e) d*C d o e := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases h:(source o,receiver e)=tag d
      · simp only [l,←h]
      · simp only [supp d o e h,mul_zero]
    _ = R o e := hco (source o) (receiver e) o e rfl rfl

end Combine

section Quotient
variable {M R F : Type*} [Fintype M] [Fintype R] [Fintype F]

/-- The physical coordinate chart splits the ambient cell basis into fixed
    radial marks M, original records R, and all remaining free cells F.
    The block-pair equations are exactly the displayed residual identity.
    Reconstruct G on that entire actual cell basis. Its radial condition
    and every prescribed record slope are literal, not a tangent oracle. -/
theorem assemble_actual_quotient_slope
    (rad radD : Matrix (M⊕(R⊕F)) O K)
    (F0 : Matrix E (M⊕(R⊕F)) K) (W : Matrix (M⊕(R⊕F)) R K)
    (s : Matrix E R K) (free : Matrix E F K)
    (res : free*rad.submatrix (fun i=>Sum.inr (Sum.inr i)) id+F0*radD-
        (F0*W)*rad.submatrix (fun i=>Sum.inr (Sum.inl i)) id =
      -(s*rad.submatrix (fun i=>Sum.inr (Sum.inl i)) id)) :
    ∃ G : Matrix E (M⊕(R⊕F)) K,
      (∀ e m,G e (.inl m)=0) ∧
      (∀ e r,G e (.inr (.inl r))+(F0*W) e r=s e r) ∧
      G*rad+F0*radD=0 := by
  classical
  let G : Matrix E (M⊕(R⊕F)) K:=fun e=>Sum.elim (fun _=>0)
    (Sum.elim (fun r=>s e r-(F0*W) e r) (fun f=>free e f))
  refine ⟨G,by intro e m; rfl,?_,?_⟩
  · intro e r
    change s e r-(F0*W) e r+(F0*W) e r=s e r
    abel
  have h : G*rad = (s-F0*W)*rad.submatrix (fun i=>Sum.inr (Sum.inl i)) id+
      free*rad.submatrix (fun i=>Sum.inr (Sum.inr i)) id := by
    ext e o
    change (∑ z : M⊕(R⊕F),G e z*rad z o)=_
    rw [Fintype.sum_sum_type]
    simp only [G,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,Fintype.sum_sum_type,
      Matrix.add_apply,Matrix.mul_apply,Matrix.sub_apply,Matrix.submatrix_apply,id_eq]
  rw [h,Matrix.sub_mul]
  have hr := congrArg (fun X : Matrix E O K=> X+s*rad.submatrix (fun i=>Sum.inr (Sum.inl i)) id) res
  rw [neg_add_cancel] at hr
  rw [←hr]
  abel

end Quotient
#print axioms physical_outer_supported
#print axioms combine_physical_pair_solutions
#print axioms assemble_actual_quotient_slope
end RectangularH3.FBOriginalV24
