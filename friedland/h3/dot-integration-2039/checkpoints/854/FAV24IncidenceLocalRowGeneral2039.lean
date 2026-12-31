import FAV24IncidenceColumnReadsV5_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b r:Nat} (P:IncPlan a b r)

theorem incLocalRowGeneral (Y:Fin r→Fin b→ℂ) (i:Fin a) (j:Fin (P.M i))
 (x:IncRows P i→ℂ) (g:{g:Fin a//g∈P.full i}) (k:Fin b) :
 (incLocalA P Y i j).mulVec x ⟨g,k⟩ =
 (∑t:Fin (P.f i),Y (incPoint P i ((P.split i j) (.inl t)).val) k *
    x (P.piv i (.inl t))) +
 (Y (incPoint P i j) k * x (P.piv i (.inr ⟨g,.inl ()⟩)) +
   ∑u:Fin (P.M g.val),Y (incPoint P g.val u) k * x (P.piv i (.inr ⟨g,.inr u⟩))) := by
 classical
 let A:=incLocalA P Y i j
 have hgroup :
     (∑h:{h:Fin a//h∈P.full i},∑v:Unit⊕Fin (P.M h.val),
       A ⟨g,k⟩ (P.piv i (.inr ⟨h,v⟩))*x (P.piv i (.inr ⟨h,v⟩))) =
     ∑v:Unit⊕Fin (P.M g.val),A ⟨g,k⟩ (P.piv i (.inr ⟨g,v⟩))*x (P.piv i (.inr ⟨g,v⟩)) := by
   refine Finset.sum_eq_single g ?_ ?_
   · intro h _ hne
     apply Finset.sum_eq_zero
     intro v _
     have hn:g≠h := Ne.symm hne
     rcases v with uu|u
     · cases uu
       simp [A,incLocalA,hn]
     · simp [A,incLocalA,hn]
   · simp
 change (∑col:IncRows P i,A ⟨g,k⟩ col*x col)=_
 rw [←Equiv.sum_comp (P.piv i) (fun col=>A ⟨g,k⟩ col*x col)]
 rw [Fintype.sum_sum_type,Fintype.sum_sigma,hgroup,Fintype.sum_sum_type]
 simp [A,incLocalA]

#print axioms incLocalRowGeneral
end
end RectangularH3.FA2039S
