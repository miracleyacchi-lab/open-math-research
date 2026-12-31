import FAV24IncidenceLocalRelationV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r:Nat} (P:IncPlan a b r)

private theorem incPerturbC_pair (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.f i)) (t:TensorIndex a b c) :
 (incPerturb P Y Z*incLocalC P Z i j) t (P.piv i (.inl h)) =
   incSpecialPairs P Y Z t ⟨i,j,(P.split i j) (.inl h)⟩ := by
 classical
 change (∑col:ArmIndex a b c r⊕IncQ P,incPerturb P Y Z t col* incLocalC P Z i j col (P.piv i (.inl h)))=_
 simp only [incLocalC,Equiv.symm_apply_apply]
 rw [Finset.sum_eq_single (Sum.inr ⟨i,j,(P.split i j) (.inl h)⟩)]
 · simp [incPerturb,Matrix.fromCols]
 · intro col _ hn; simp [hn]
 · simp

private theorem incPerturbC_other (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (g:{g:Fin a//g∈P.full i}) (u:Unit⊕Fin (P.M g.val))
 (t:TensorIndex a b c) :
 (incPerturb P Y Z*incLocalC P Z i j) t (P.piv i (.inr ⟨g,u⟩))=0 := by
 classical
 change (∑col:ArmIndex a b c r⊕IncQ P,incPerturb P Y Z t col*incLocalC P Z i j col (P.piv i (.inr ⟨g,u⟩)))=0
 apply Finset.sum_eq_zero
 intro col _
 rcases col with ar|q
 · change (0:ℂ)*incLocalC P Z i j (.inl ar) (P.piv i (.inr ⟨g,u⟩))=0
   exact zero_mul _
 · rcases u with uu|v
   · cases uu
     simp [incLocalC]
   · simp [incLocalC]

private theorem incPerturbD_col (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) (t:TensorIndex a b c) :
 (incPerturb P Y Z*incLocalTailD P (c:=c) i j) t h=
  incSpecialPairs P Y Z t ⟨i,j,(P.split i j) (.inr h)⟩ := by
 classical
 change (∑col:ArmIndex a b c r⊕IncQ P,incPerturb P Y Z t col*
   (if col=Sum.inr ⟨i,j,(P.split i j) (.inr h)⟩ then 1 else 0))=_
 rw [Finset.sum_eq_single (Sum.inr ⟨i,j,(P.split i j) (.inr h)⟩)]
 · simp [incPerturb,Matrix.fromCols]
 · intro col _ hn; simp [hn]
 · simp

theorem incPerturbC_action (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (x:IncRows P i→ℂ) (t:TensorIndex a b c) :
 (incPerturb P Y Z).mulVec ((incLocalC P Z i j).mulVec x) t=
   ∑h:Fin (P.f i),incSpecialPairs P Y Z t ⟨i,j,(P.split i j) (.inl h)⟩*
      x (P.piv i (.inl h)) := by
 classical
 rw [Matrix.mulVec_mulVec]
 change (∑col:IncRows P i,(incPerturb P Y Z*incLocalC P Z i j) t col*x col)=_
 rw [←Equiv.sum_comp (P.piv i) (fun col=>(incPerturb P Y Z*incLocalC P Z i j) t col*x col)]
 rw [Fintype.sum_sum_type,Fintype.sum_sigma]
 have hz:(∑g:{g:Fin a//g∈P.full i},∑u:Unit⊕Fin (P.M g.val),
     (incPerturb P Y Z*incLocalC P Z i j) t (P.piv i (.inr ⟨g,u⟩))*
         x (P.piv i (.inr ⟨g,u⟩)))=0 := by
   apply Finset.sum_eq_zero
   intro g _
   apply Finset.sum_eq_zero
   intro u _
   rw [incPerturbC_other P Y Z i j g u t,zero_mul]
 rw [hz,add_zero]
 apply Finset.sum_congr rfl
 intro h _
 rw [incPerturbC_pair P Y Z i j h t]

theorem incPerturbD_action (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (w:Fin (P.d i)→ℂ) (t:TensorIndex a b c) :
 (incPerturb P Y Z).mulVec ((incLocalTailD P (c:=c) i j).mulVec w) t=
 ∑h:Fin (P.d i),incSpecialPairs P Y Z t ⟨i,j,(P.split i j) (.inr h)⟩*w h := by
 classical
 rw [Matrix.mulVec_mulVec]
 change (∑h:Fin (P.d i),(incPerturb P Y Z*incLocalTailD P (c:=c) i j) t h*w h)=_
 apply Finset.sum_congr rfl
 intro h _
 rw [incPerturbD_col P Y Z i j h t]
#print axioms incPerturbC_action
#print axioms incPerturbD_action
end
end RectangularH3.FA2039S
