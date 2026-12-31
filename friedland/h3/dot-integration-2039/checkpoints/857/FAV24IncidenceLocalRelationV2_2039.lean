import FAV24IncidenceLocalRowGeneral2039
import FAV24IncidenceLocalTailBank2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r:Nat} (P:IncPlan a b r)

theorem incSplit_sum {A:Type*} [AddCommMonoid A] (i:Fin a) (j:Fin (P.M i))
 (x:Fin (P.M i)→A) :
 (∑t:Fin (P.f i),x ((P.split i j) (.inl t)).val)+
 (∑t:Fin (P.d i),x ((P.split i j) (.inr t)).val)+x j =
 ∑h:Fin (P.M i),x h := by
 classical
 have h:=Equiv.sum_comp (P.split i j) (fun h:{h:Fin (P.M i)//h≠j}=>x h.val)
 rw [Fintype.sum_sum_type] at h
 rw [h]
 rw [←Finset.sum_subtype (Finset.univ.erase j) (fun h=>by simp) x]
 exact Finset.sum_erase_add _ _ (Finset.mem_univ j)

def incRelationCoeff (i:Fin a) (j:Fin (P.M i)) (α:Fin (P.M i)→ℂ)
 (γ:∀g:{g:Fin a//g∈P.full i},Fin (P.M g.val)→ℂ) : IncRows P i→ℂ :=
 fun k=>match (P.piv i).symm k with
 | .inl t=>α ((P.split i j) (.inl t)).val
 | .inr ⟨_g,.inl _⟩=>α j
 | .inr ⟨g,.inr u⟩=>γ g u

def incRelationTail (i:Fin a) (j:Fin (P.M i)) (α:Fin (P.M i)→ℂ) : Fin (P.d i)→ℂ :=
 fun t=>α ((P.split i j) (.inr t)).val

theorem incRelationCancel (Y:Fin r→Fin b→ℂ) (i:Fin a) (j:Fin (P.M i))
 (α:Fin (P.M i)→ℂ) (γ:∀g:{g:Fin a//g∈P.full i},Fin (P.M g.val)→ℂ)
 (hRel:∀g:{g:Fin a//g∈P.full i},∀k:Fin b,
   (∑h:Fin (P.M i),Y (incPoint P i h) k*α h)+
     (∑u:Fin (P.M g.val),Y (incPoint P g.val u) k*γ g u)=0) :
 (incLocalA P Y i j).mulVec (incRelationCoeff P i j α γ)+
   (incLocalTailV P Y i j).mulVec (incRelationTail P i j α)=0 := by
 classical
 funext row
 rcases row with ⟨g,k⟩
 change (incLocalA P Y i j).mulVec (incRelationCoeff P i j α γ) ⟨g,k⟩+
   (incLocalTailV P Y i j).mulVec (incRelationTail P i j α) ⟨g,k⟩=0
 rw [incLocalRowGeneral]
 simp only [incRelationCoeff,Equiv.symm_apply_apply]
 change ((∑t:Fin (P.f i),Y (incPoint P i ((P.split i j) (.inl t)).val) k*
     α ((P.split i j) (.inl t)).val)+
   (Y (incPoint P i j) k*α j+
     ∑u:Fin (P.M g.val),Y (incPoint P g.val u) k*γ g u))+
   (∑t:Fin (P.d i),Y (incPoint P i ((P.split i j) (.inr t)).val) k*
     α ((P.split i j) (.inr t)).val)=0
 calc
   _ = ((∑t:Fin (P.f i),Y (incPoint P i ((P.split i j) (.inl t)).val) k*
     α ((P.split i j) (.inl t)).val)+
       (∑t:Fin (P.d i),Y (incPoint P i ((P.split i j) (.inr t)).val) k*
         α ((P.split i j) (.inr t)).val)+Y (incPoint P i j) k*α j)+
          ∑u:Fin (P.M g.val),Y (incPoint P g.val u) k*γ g u := by ring
   _ = 0 := by
      rw [incSplit_sum P i j (fun h=>Y (incPoint P i h) k*α h)]
      exact hRel g k

#print axioms incSplit_sum
#print axioms incRelationCancel
end
end RectangularH3.FA2039S
