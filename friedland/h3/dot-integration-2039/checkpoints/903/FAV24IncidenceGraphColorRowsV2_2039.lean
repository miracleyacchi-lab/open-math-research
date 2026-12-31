import FAV24IncidenceMomentCoordinatesV3_2039
import FAV24IncidenceColorBasis2039
import FAV24IncidenceSeatPinFill2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {b q k M:Nat}

theorem incGraphColorRows
 (G:IncGraph b q) (eB:Fin k↪Fin b)
 (piv:Fin k↪IncGraphFree G)
 (read:∀(w:IncGraphFree G) (j:Fin k),incGraphBasis G w (eB j)=if w=piv j then 1 else 0)
 (mass:M+q=b) (fit:k≤M) (color:Fin M→Fin k)
 (pins:∀p,color (Fin.castLEEmb fit p)=p) :
 ∃Y:Fin M→Fin b→ℂ,
   (∀h,Matrix.vecMul (Y h) (incGraphQ G)=0) ∧
   (∀v,Matrix.vecMul v (incGraphQ G)=0→∃α:Fin M→ℂ,(∑h,α h • Y h)=v) ∧
   (∀α:Fin M→ℂ,(∑h,α h • Y h)=0→α=0) ∧
   (∀h j,Y h (eB j)=if color h=j then 1 else 0) := by
 classical
 let W:=IncGraphFree G
 let WF:={w:W//w∉Set.range piv}
 have cardW:Fintype.card W=M:=by
   dsimp [W,IncGraphFree]
   rw [Fintype.card_subtype_compl (fun u:Fin b=>u∈Set.range G.sel),Fintype.card_range,
     Fintype.card_fin,Fintype.card_fin]
   omega
 have cardWF:Fintype.card WF=M-k:=by
   dsimp [WF]
   rw [Fintype.card_subtype_compl (fun w:W=>w∈Set.range piv),Fintype.card_range,
      Fintype.card_fin,cardW]
 let eF:Fin (M-k)≃WF:=(Fintype.equivFinOfCardEq cardWF).symm
 let enum:Fin k⊕Fin (M-k)≃W:=
    (Equiv.sumCongr (Equiv.refl _) eF).trans (incSeatSplit piv)
 have enP(p:Fin k):enum (.inl p)=piv p:=rfl
 have enF(z:Fin (M-k)):enum (.inr z)=(eF z).val:=rfl
 let idx:Fin k⊕Fin (M-k)≃Fin M :=
    finSumFinEquiv.trans (finCongr (show k+(M-k)=M by omega))
 have idxP(p:Fin k):idx (.inl p)=Fin.castLEEmb fit p:=Fin.ext rfl
 let B:Fin k⊕Fin (M-k)→(Fin b→ℂ):=fun w=>incGraphBasis G (enum w)
 let c:Fin (M-k)→Fin k:=fun z=>color (idx (.inr z))
 let Y:Fin M→Fin b→ℂ:=fun h=>incColorBasis B c (idx.symm h)
 have vind:∀α:Fin k⊕Fin (M-k)→ℂ,(∑x,α x • B x)=0→α=0:=by
   intro α h
   let β:W→ℂ:=fun w=>α (enum.symm w)
   have he:=Equiv.sum_comp enum (fun w:W=>β w • incGraphBasis G w)
   change (∑x,β (enum x) • B x)=∑w:W,β w • incGraphBasis G w at he
   simp only [β,Equiv.symm_apply_apply] at he
   have hz:=incGraphBasis_independent G β (he.symm.trans h)
   funext x
   have hh:=congrFun hz (enum x)
   simpa [β] using hh
 have vk(x:Fin k⊕Fin (M-k)):Matrix.vecMul (B x) (incGraphQ G)=0:=
   incGraphBasis_kill G (enum x)
 refine ⟨Y,?_,?_,?_,?_⟩
 · intro h
   unfold Y
   rcases idx.symm h with p|z
   · exact vk (.inl p)
   · change Matrix.vecMul (B (.inr z)+B (.inl (c z))) (incGraphQ G)=0
     rw [Matrix.add_vecMul,vk,vk,add_zero]
 · intro v hv
   let α:Fin k⊕Fin (M-k)→ℂ:=fun x=>v (enum x).val
   have he:=Equiv.sum_comp enum (fun w:W=>v w.val • incGraphBasis G w)
   change (∑x,α x • B x)=∑w:W,v w.val • incGraphBasis G w at he
   have hb:(∑x,α x • B x)=v:=he.trans (incGraphBasis_expand G v hv).symm
   let γ:Fin M→ℂ:=fun h=>incColorUnchange c α (idx.symm h)
   refine ⟨γ,?_⟩
   have hc:=Equiv.sum_comp idx (fun h:Fin M=>γ h • Y h)
   simp only [γ,Y,Equiv.symm_apply_apply] at hc
   exact hc.symm.trans ((incColorBasis_lift B c α).trans hb)
 · intro α h
   have he:=Equiv.sum_comp idx (fun x:Fin M=>α x • Y x)
   simp only [Y,Equiv.symm_apply_apply] at he
   have hz:=incColorBasis_independent B c vind (fun x=>α (idx x)) (he.trans h)
   funext x
   have hh:=congrFun hz (idx.symm x)
   simpa using hh
 · intro h j
   -- Work at a literal original row by rewriting h to idx x.
   rw [←idx.apply_symm_apply h]
   let x:=idx.symm h
   change Y (idx x) (eB j)=if color (idx x)=j then 1 else 0
   simp only [Y,Equiv.symm_apply_apply]
   rcases x with p|z
   · change B (.inl p) (eB j)=_
     rw [show color (idx (.inl p))=p by rw [idxP,pins]]
     change incGraphBasis G (enum (.inl p)) (eB j)=_
     rw [read,enP]
     by_cases hp:p=j
     · simp [hp]
     · have hn:piv p≠piv j:=fun h=>hp (piv.injective h)
       simp [hp,hn]
   · change (B (.inr z)+B (.inl (c z))) (eB j)=_
     change incGraphBasis G (enum (.inr z)) (eB j)+
       incGraphBasis G (enum (.inl (c z))) (eB j)=_
     rw [read,read,enF,enP]
     have hn:(eF z).val≠piv j:=fun he=>(eF z).property ⟨j,he.symm⟩
     simp [hn,c]

#print axioms incGraphColorRows
end
end RectangularH3.FA2039S
