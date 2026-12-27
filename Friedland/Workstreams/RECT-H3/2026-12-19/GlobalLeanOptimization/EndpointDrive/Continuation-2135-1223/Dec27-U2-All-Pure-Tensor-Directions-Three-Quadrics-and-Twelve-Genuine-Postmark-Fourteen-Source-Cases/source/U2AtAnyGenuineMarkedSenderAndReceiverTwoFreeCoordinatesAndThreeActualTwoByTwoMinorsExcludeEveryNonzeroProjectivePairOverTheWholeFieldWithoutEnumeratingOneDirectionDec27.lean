import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace RectangularH3.Gale.OriginalPureTwoDec27
open Matrix Module Submodule
open scoped BigOperators Matrix
noncomputable section
/-- A concrete reduction with two remaining coordinates in the *actual*
row equations. All equalities are plain matrix entries over the field. -/
theorem reduce_original_two_free_columns {K A I:Type}[Field K][Fintype A][Fintype I][DecidableEq A]
 (F:Matrix I A K)(L:Matrix A I K)(U V:A→K)(f g:A)
 (cert:∀i j,(L*F) i j + (if j=f then U i else 0) + (if j=g then V i else 0) = if i=j then 1 else 0)
 (v:A→K)(hv:F.mulVec v=0)(i:A):
 v i=U i*v f+V i*v g:=by
 classical
 have eq:=Finset.sum_congr (s:=Finset.univ) rfl (fun j _=>congrArg (fun c:K=>c*v j) (cert i j))
 have hz:(L*F).mulVec v=0:=by rw [←Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
 have zi:(∑j,(L*F) i j*v j)=0:=congrFun hz i
 simpa [add_mul,ite_mul,Finset.sum_add_distrib,zi] using eq.symm

/-- The three selected 2x2 determinant coefficients must span all three
degree-two monomials in the only two free coordinates. This identities-
only condition excludes actual decomposable tensors over ANY field, not
just a search through its rational projective points. -/
theorem no_original_pure_nonzero_pair_of_full_three_quadrics_on_the_whole_true_two_coordinate_kernel
 {K A B I:Type}[Field K][Fintype A][Fintype B][Fintype I][DecidableEq A][DecidableEq B]
 (F:Matrix I (A×B) K)(L:Matrix (A×B) I K)(U V:A×B→K)(f g:A×B)
 (cert:∀i j,(L*F) i j + (if j=f then U i else 0) + (if j=g then V i else 0) = if i=j then 1 else 0)
 (a b:Fin 3→A)(c d:Fin 3→B)(H:Matrix (Fin 3) (Fin 3) K):
 let tri:Matrix (Fin 3)(Fin 3)K:=fun k=>![
  U (a k,c k)*U (b k,d k)-U (a k,d k)*U (b k,c k),
  U (a k,c k)*V (b k,d k)+V (a k,c k)*U (b k,d k)-U (a k,d k)*V (b k,c k)-V (a k,d k)*U (b k,c k),
  V (a k,c k)*V (b k,d k)-V (a k,d k)*V (b k,c k)]
 H*tri=1→∀l:A→K,∀z:B→K,F.mulVec (fun j=>l j.1*z j.2)=0→l=0 ∨ z=0:=by
 classical
 intro tri inv l z hz
 let q:A×B→K:=fun j=>l j.1*z j.2
 let α:=q f
 let β:=q g
 have eq(i:A)(j:B):l i*z j=U (i,j)*α+V (i,j)*β:=
   reduce_original_two_free_columns F L U V f g cert q hz (i,j)
 let squares:Fin 3→K:=![α*α,α*β,β*β]
 have ht:tri.mulVec squares=0:=by
   funext k
   have minor:(l (a k)*z (c k))*(l (b k)*z (d k))-(l (a k)*z (d k))*(l (b k)*z (c k))=0:=by ring
   rw[eq (a k) (c k),eq (b k) (d k),eq (a k) (d k),eq (b k) (c k)] at minor
   simp [tri,squares,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
   linear_combination minor
 have zero:squares=0:=by
   calc
     squares=(1:Matrix (Fin 3)(Fin 3)K).mulVec squares := (Matrix.one_mulVec _).symm
     _=H.mulVec (tri.mulVec squares):=by rw [Matrix.mulVec_mulVec,inv]
     _=0:=by rw [ht,Matrix.mulVec_zero]
 have ha:α=0:=by
   have w:α*α=0:=congrFun zero 0
   exact (mul_eq_zero.mp w).elim id id
 have hb:β=0:=by
   have w:β*β=0:=congrFun zero 2
   exact (mul_eq_zero.mp w).elim id id
 by_cases hl:l=0
 · exact Or.inl hl
 · right
   obtain ⟨i,hi⟩:∃i,l i≠0:=by by_contra! h;exact hl (funext h)
   funext j
   have h:l i*z j=0:=by simpa only [ha,hb,mul_zero,add_zero] using eq i j
   exact (mul_eq_zero.mp h).resolve_left hi
end
end RectangularH3.Gale.OriginalPureTwoDec27
