import U2AtAnyGenuineMarkedSenderAndReceiverTwoFreeCoordinatesAndThreeActualTwoByTwoMinorsExcludeEveryNonzeroProjectivePairOverTheWholeFieldWithoutEnumeratingOneDirectionDec27MatrixTypeR2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Pi
namespace RectangularH3.Gale.OriginalPureTwoDec27
open Matrix Module Submodule
open scoped BigOperators
noncomputable section
/-- This is the literal post-mark (14) on genuine coordinates: a single
marked receiver quotient is filled by the evaluated owner components of
EVERY nonzero original sender, over the entire field. -/
theorem all_marked_original_sender_components_span_the_whole_shared_receiver_iff_the_physical_flattening_kills_no_nonzero_decomposable_pair
 {K A B I:Type}[Field K][Fintype A][Fintype B][Fintype I](F:Matrix I (A×B) K):
 (∀z:B→K,z≠0→span K (Set.range (fun i:I=>fun a:A=>∑b:B,F i (a,b)*z b))=⊤) ↔
 (∀y:A→K,∀z:B→K,F.mulVec (fun w=>y w.1*z w.2)=0→y=0 ∨ z=0):=by
 classical
 let g(i:I)(z:B→K)(a:A):K:=∑b:B,F i (a,b)*z b
 have eval(y:A→K)(z:B→K)(i:I):
    (F.mulVec (fun w=>y w.1*z w.2)) i=∑a:A,y a*g i z a:=by
   change (∑w:A×B,F i w*(y w.1*z w.2))=_
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro a _
   change (∑b:B,F i (a,b)*(y a*z b))=y a*(∑b:B,F i (a,b)*z b)
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro b _
   ring
 constructor
 · intro good y z hz
   by_cases zero:z=0
   · exact Or.inr zero
   · left
     let l:(A→K)→ₗ[K]K:=∑a:A,y a • LinearMap.proj a
     have li(v:A→K):l v=∑a:A,y a*v a:=by simp [l,LinearMap.sum_apply,smul_eq_mul]
     have range:span K (Set.range (fun i:I=>g i z))≤l.ker:=by
       apply Submodule.span_le.mpr
       rintro v ⟨i,rfl⟩
       change l (g i z)=0
       rw [li,←eval]
       exact congrFun hz i
     rw [show span K (Set.range (fun i:I=>g i z))=⊤ from good z zero] at range
     have ln:l=0:=LinearMap.ker_eq_top.mp (top_unique range)
     funext a
     have E:l (Pi.single a 1)=0:=by rw [ln];rfl
     simpa [li,Pi.single_apply] using E
 · intro test z nz
   by_contra bad
   obtain ⟨l,ln,hl⟩:=(span K (Set.range (fun i:I=>g i z))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
   let y:A→K:=fun a=>l (Pi.single a 1)
   have applyL(v:A→K):l v=∑a:A,y a*v a:=by
     have h:=congrArg l (pi_eq_sum_univ' v)
     simpa only [map_sum,map_smul,smul_eq_mul,y,mul_comm] using h
   have hy:y≠0:=by
     intro zero
     apply ln
     ext v
     simp [applyL,zero]
   have kill:F.mulVec (fun w=>y w.1*z w.2)=0:=by
     funext i
     rw [eval,←applyL]
     exact hl (Submodule.subset_span (Set.mem_range_self i))
   exact (test y z kill).elim hy nz
end
end RectangularH3.Gale.OriginalPureTwoDec27
