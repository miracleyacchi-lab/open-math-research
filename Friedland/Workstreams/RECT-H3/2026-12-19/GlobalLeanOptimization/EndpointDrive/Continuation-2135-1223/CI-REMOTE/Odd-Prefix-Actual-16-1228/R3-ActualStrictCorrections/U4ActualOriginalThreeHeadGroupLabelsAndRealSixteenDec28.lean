import U4OriginalOneCommonIndependentMarkTableCannotPayTheActualProjectiveOwnerAndAllGenuineGroupSurplusCountsDec27
import Mathlib.Tactic.Ring
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- The original local owner/outside group labels are exactly one index
per marked pair, no duplication, and each point owns its actual B and C
coordinate labels. -/
def originalHeadGroupLabelEquiv (B C t groups:ℕ)(size:Fin groups→ℕ):
 V24LocalActualMarkLabelsDec27 B C t groups size≃((Fin t⊕(Σ i:Fin groups,Fin (size i)))×(Fin B⊕Fin C)) where
 toFun:=fun p=>match p with
   | .inl (i,w)=>(.inl i,w)
   | .inr ⟨i,(j,w)⟩=>(.inr ⟨i,j⟩,w)
 invFun:=fun p=>match p with
   | (.inl i,w)=>.inl (i,w)
   | (.inr ⟨i,j⟩,w)=>.inr ⟨i,(j,w)⟩
 left_inv:=by rintro (⟨i,w⟩|⟨i,j,w⟩) <;> rfl
 right_inv:=by rintro ⟨p,w⟩;rcases p with i|⟨i,j⟩ <;> rfl

/-- Actual original equation (16), consuming the head's own bill and
real outside group sizes, not a generic promised budget. -/
theorem real_original_three_head_equation_sixteen_pays_every_actual_external_group_charge_dec28
 {B C t groups r:ℕ}(hb:0<B)(hc:0<C)(size:Fin groups→ℕ)(pos:∀i,0<size i)
 (total:t+∑i,size i=r)(rankle:r≤B*C)
 (sixteen:3*(B*C-r)≤t*(B+C-2)+∑i,size i*(size i-1)):
 3*B*C-t*(B+C+1)≤∑i,size i*(3+size i-1) := by
 have l:B+C-2+2=B+C:=by omega
 have h:t*(B+C-2)+3*t=t*(B+C+1):=by
   calc _=t*(B+C-2+3):=by ring
        _=_:=by rw[show B+C-2+3=B+C+1 by omega]
 have sum:∑i,size i*(3+size i-1)=3*(∑i,size i)+∑i,size i*(size i-1):=by
   calc _=∑i,(3*size i+size i*(size i-1)):=by
           apply Finset.sum_congr rfl;intro i _
           have u:3+size i-1=3+(size i-1):=by have p:=pos i;omega
           rw[u];ring
        _=_:=by rw[Finset.sum_add_distrib,Finset.mul_sum]
 have realArea:(B*C-r)+r=B*C:=Nat.sub_add_cancel rankle
 have triple:3*(B*C-r)+3*r=3*(B*C):=by
   rw[←Nat.mul_add,realArea]
 rw[Nat.mul_assoc,sum]
 omega

end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
