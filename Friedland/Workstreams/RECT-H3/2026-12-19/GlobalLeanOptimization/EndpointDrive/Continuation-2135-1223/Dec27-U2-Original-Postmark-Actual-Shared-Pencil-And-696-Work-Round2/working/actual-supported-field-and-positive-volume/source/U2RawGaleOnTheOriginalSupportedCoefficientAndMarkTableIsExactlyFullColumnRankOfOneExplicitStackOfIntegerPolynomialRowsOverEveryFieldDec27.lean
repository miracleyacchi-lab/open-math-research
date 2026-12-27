import PhysicalGaleRaw2135
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.Eval
namespace RectangularH3.Gale
open Matrix LinearMap
open scoped BigOperators
noncomputable section
abbrev U2RawStackRowsDec27 (a b r k n:ℕ):=
 (Fin n×Fin r)⊕(Fin n×Fin a)⊕(Fin n×Fin b)⊕(Fin k×Fin b×Fin a)
abbrev U2RawStackColsDec27 (a b n:ℕ):=Fin n×Fin b×Fin a
/-- The four native equations in their original order: total point evaluations,
owner y-polars, owner x-polars, and the shared Gale sums on every cell. -/
def u2RawOriginalStackDec27 {T:Type*}[CommRing T]{a b r k n:ℕ}
 (e:Fin n→Fin r)(G:Fin k→Fin n→T)(x:Fin r→Fin a→T)(y:Fin r→Fin b→T):
 Matrix (U2RawStackRowsDec27 a b r k n) (U2RawStackColsDec27 a b n) T:=
 fun row q=>match row with
 | .inl (i,t)=>if q.1=i then y t q.2.1*x t q.2.2 else 0
 | .inr (.inl (i,u))=>if q.1=i ∧ q.2.2=u then y (e i) q.2.1 else 0
 | .inr (.inr (.inl (i,j)))=>if q.1=i ∧ q.2.1=j then x (e i) q.2.2 else 0
 | .inr (.inr (.inr (l,j,u)))=>if q.2.1=j ∧ q.2.2=u then G l q.1 else 0

theorem u2_the_literal_fully_stacked_point_owner_and_gale_rows_evaluate_on_the_same_original_unknown_block_tuple_without_needing_any_polar_basis_or_integer_lift_of_a_projector_dec27
 {T:Type*}[CommRing T]{a b r k n:ℕ}
 (e:Fin n→Fin r)(G:Fin k→Fin n→T)(x:Fin r→Fin a→T)(y:Fin r→Fin b→T)(w:U2RawStackColsDec27 a b n→T):
 let out:=(u2RawOriginalStackDec27 e G x y)*ᵥw
 (∀i t,out (.inl (i,t))=∑j:Fin b,y t j*(∑u:Fin a,x t u*w (i,j,u))) ∧
 (∀i u,out (.inr (.inl (i,u)))=∑j:Fin b,y (e i) j*w (i,j,u)) ∧
 (∀i j,out (.inr (.inr (.inl (i,j))))=∑u:Fin a,x (e i) u*w (i,j,u)) ∧
 (∀l j u,out (.inr (.inr (.inr (l,j,u))))=∑i:Fin n,G l i*w (i,j,u)):=by
 classical
 dsimp only
 refine ⟨?_,?_,?_,?_⟩ <;> intros <;>
 simp [u2RawOriginalStackDec27, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      ite_mul, Finset.mul_sum, mul_assoc, and_iff_right_iff_imp]

theorem u2_the_original_raw_gale_condition_over_any_field_is_identically_the_injectivity_of_all_four_polynomial_row_blocks_without_ever_choosing_any_mark_dependent_basis_dec27
 {T:Type*}[Field T]{a b r k n:ℕ}
 (e:Fin n→Fin r)(G:Fin k→Fin n→T)(x:Fin r→Fin a→T)(y:Fin r→Fin b→T):
 RawFieldDirect2135 e G x y ↔Function.Injective ((u2RawOriginalStackDec27 e G x y).mulVec):=by
 classical
 let A:=u2RawOriginalStackDec27 e G x y
 constructor
 · intro direct
   change Function.Injective A.mulVecLin
   apply (ker_eq_bot).mp
   apply ker_eq_bot'.mpr
   intro w kill
   change A*ᵥw=0 at kill
   obtain ⟨one,two,three,four⟩:=u2_the_literal_fully_stacked_point_owner_and_gale_rows_evaluate_on_the_same_original_unknown_block_tuple_without_needing_any_polar_basis_or_integer_lift_of_a_projector_dec27 e G x y w
   let B:=fun i j u=>w (i,j,u)
   have vanished:=direct B (fun i t=>(one i t).symm.trans (congrFun kill (.inl (i,t))))
    (fun i u=>(two i u).symm.trans (congrFun kill (.inr (.inl (i,u)))))
    (fun i j=>(three i j).symm.trans (congrFun kill (.inr (.inr (.inl (i,j))))))
    (fun l j u=>(four l j u).symm.trans (congrFun kill (.inr (.inr (.inr (l,j,u))))))
   funext q;exact congrFun (congrFun (vanished q.1) q.2.1) q.2.2
 · intro inj B atMarks right left shared
   let w:U2RawStackColsDec27 a b n→T:=fun q=>B q.1 q.2.1 q.2.2
   obtain ⟨one,two,three,four⟩:=u2_the_literal_fully_stacked_point_owner_and_gale_rows_evaluate_on_the_same_original_unknown_block_tuple_without_needing_any_polar_basis_or_integer_lift_of_a_projector_dec27 e G x y w
   have kill:A*ᵥw=0:=by
    funext row
    rcases row with ⟨i,t⟩ | (⟨i,u⟩ | (⟨i,j⟩ | ⟨l,j,u⟩))
    · exact (one i t).trans (atMarks i t)
    · exact (two i u).trans (right i u)
    · exact (three i j).trans (left i j)
    · exact (four l j u).trans (shared l j u)
   have zero:w=0:=inj (kill.trans (Matrix.mulVec_zero A).symm)
   intro i;funext j u;exact congrFun zero (i,j,u)

theorem u2_evaluating_the_original_integer_polynomial_row_stack_is_the_literal_row_stack_on_the_evaluated_marks_and_table_dec27
 {S T:Type*}[CommRing S][CommRing T]{a b r k n:ℕ}(f:S→+*T)
 (e:Fin n→Fin r)(G:Fin k→Fin n→S)(x:Fin r→Fin a→S)(y:Fin r→Fin b→S):
 (u2RawOriginalStackDec27 e G x y).map f=
 u2RawOriginalStackDec27 e (fun l i=>f (G l i)) (fun t u=>f (x t u)) (fun t j=>f (y t j)):=by
 ext row q
 rcases row with ⟨i,t⟩ | (⟨i,u⟩ | (⟨i,j⟩ | ⟨l,j,u⟩)) <;>
  simp [u2RawOriginalStackDec27,apply_ite f]
end
end RectangularH3.Gale
