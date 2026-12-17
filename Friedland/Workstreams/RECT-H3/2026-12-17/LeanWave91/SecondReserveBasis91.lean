import SecondReserveCount91
import SecondReserveEval91
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def truncFactors91 (I J R : Finset K) (r : K) :
    TruncIdx91 I J R → K[X] × K[X] :=
  Sum.elim (Sum.elim (fun _ => (nodesPoly I,nodesPoly J))
    (fun p => (leftSwap I p.1 p.2,rightSwap J p.1 p.2)))
    (fun u => (extraLeft91 I u r,extraRight91 I J u r))

theorem trunc_factors_degrees91 (I J R : Finset K) (r : K) (i : TruncIdx91 I J R) :
    (truncFactors91 I J R r i).1.natDegree ≤ I.card ∧
      (truncFactors91 I J R r i).2.natDegree ≤ J.card := by
  rcases i with (⟨⟩|p)|u
  · exact ⟨nodes_degree91 I,nodes_degree91 J⟩
  · exact ⟨replace_degree91 I p.1.property,replace_degree91 J p.2.property⟩
  · exact extra_degrees91 I J ((Finset.mem_sdiff.mp u.property).1)

noncomputable def truncCoeff91 (I J R : Finset K) (r : K) (i : TruncIdx91 I J R) :
    CoeffGrid91 I.card J.card → K :=
  coeffProduct91 I.card J.card (truncFactors91 I J R r i).1 (truncFactors91 I J R r i).2

theorem trunc_eval91 (I J R : Finset K) (r : K) (i : TruncIdx91 I J R) (x : K×K) :
    evalGrid91 x.1 x.2 (truncCoeff91 I J R r i) =
      Sum.elim (oldRows91 I J) (fun u : ↥((I ∪ J) \ R) => addedRow91 I J r u) i x := by
  have h := trunc_factors_degrees91 I J R r i
  rw [truncCoeff91,eval_coeff_product91 _ _ _ _ h.1 h.2]
  rcases i with (⟨⟩|p)|u <;> rfl

theorem trunc_coeff_independent91 (I J R : Finset K) (hIJ : Disjoint I J)
    (r : K) (hr : r∉I ∪ J) : LinearIndependent K (truncCoeff91 I J R r) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff h
  apply Fintype.linearIndependent_iff.mp (truncated_rows_independent91 I J R hIJ r hr) coeff
  funext x
  have hx := congrArg (evalGrid91 x.1 x.2) h
  rw [map_sum,map_zero] at hx
  simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, Pi.zero_apply,trunc_eval91] using hx

noncomputable def truncKernelRow91 (I J R : Finset K) (hIJ : Disjoint I J) (hR : R ⊆ I ∪ J)
    (r : K) (hr : r∉I ∪ J) (i : TruncIdx91 I J R) :
    LinearMap.ker (diagonalEval91 R I.card J.card) :=
  ⟨truncCoeff91 I J R r i, by
    funext t
    change evalGrid91 t.val t.val (truncCoeff91 I J R r i) = 0
    rw [trunc_eval91 I J R r i (t.val,t.val)]
    exact trunc_retained91 I J R hIJ hR r hr i t.val t.property⟩

theorem trunc_kernel_dim91 (I J R : Finset K) (hIJ : Disjoint I J) (hR : R ⊆ I ∪ J)
    (r : K) (hr : r∉I ∪ J) :
    Module.finrank K (LinearMap.ker (diagonalEval91 R I.card J.card)) =
      Fintype.card (TruncIdx91 I J R) := by
  have he := LinearMap.finrank_range_add_finrank_ker (diagonalEval91 R I.card J.card)
  rw [LinearMap.range_eq_top.mpr (diagonal_onto91 I J R hIJ hR r hr),finrank_top,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at he
  rw [trunc_count91 I J R hIJ hR]
  simp only [Fintype.card_coe,CoeffGrid91,Fintype.card_prod,Fintype.card_fin] at he
  exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ |>.trans he) 

/-- The actual original product, swaps and fresh-root products form a basis
of all retained equations at the explicit chart configuration. -/
noncomputable def truncKernelBasis91 (I J R : Finset K) (hIJ : Disjoint I J) (hR : R ⊆ I ∪ J)
    (r : K) (hr : r∉I ∪ J) :
    Module.Basis (TruncIdx91 I J R) K (LinearMap.ker (diagonalEval91 R I.card J.card)) := by
  classical
  let v := truncKernelRow91 I J R hIJ hR r hr
  have hv : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff h
    apply Fintype.linearIndependent_iff.mp (trunc_coeff_independent91 I J R hIJ r hr) coeff
    have hh := congrArg (LinearMap.ker (diagonalEval91 R I.card J.card)).subtype h
    rw [map_sum,map_zero] at hh
    simpa [v,truncKernelRow91] using hh
  have hn : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv,trunc_kernel_dim91 I J R hIJ hR r hr]
  exact Module.Basis.mk hv hn.ge

#print axioms trunc_kernel_dim91
#print axioms truncKernelBasis91
end RectangularH3.SecondReserve90
