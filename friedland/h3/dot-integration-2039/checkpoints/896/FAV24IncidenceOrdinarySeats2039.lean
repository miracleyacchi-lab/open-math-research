import FAV24IncidenceSeatPinFill2039
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

abbrev IncOrdCell (e k m d:Nat) :=
 {x:Fin e×Fin k//¬(x.1.val<m ∧ x.2.val<d+1)}

theorem incOrdCell_card {e k m d:Nat} (me:m≤e) (dk:d+1≤k) :
 Fintype.card (IncOrdCell e k m d)=e*k-m*(d+1) := by
 classical
 let S:Fin m×Fin (d+1)↪Fin e×Fin k :=
   ⟨fun x=>(Fin.castLEEmb me x.1,Fin.castLEEmb dk x.2),by
     intro x y h
     exact Prod.ext ((Fin.castLEEmb me).injective (congrArg Prod.fst h))
        ((Fin.castLEEmb dk).injective (congrArg Prod.snd h))⟩
 have hr(x:Fin e×Fin k):x∈Set.range S↔x.1.val<m ∧ x.2.val<d+1:=by
   constructor
   · rintro ⟨y,rfl⟩
     exact ⟨y.1.isLt,y.2.isLt⟩
   · rintro ⟨h1,h2⟩
     refine ⟨(⟨x.1.val,h1⟩,⟨x.2.val,h2⟩),?_⟩
     apply Prod.ext <;> apply Fin.ext <;> rfl
 let eq:IncOrdCell e k m d≃{x:Fin e×Fin k//x∉Set.range S}:=
   { toFun:=fun x=>⟨x.val,fun h=>x.property ((hr x.val).mp h)⟩
     invFun:=fun x=>⟨x.val,fun h=>x.property ((hr x.val).mpr h)⟩
     left_inv:=fun x=>rfl
     right_inv:=fun x=>rfl }
 rw [Fintype.card_congr eq,Fintype.card_subtype_compl (fun x:Fin e×Fin k=>x∈Set.range S),
    Fintype.card_range]
 simp only [Fintype.card_prod,Fintype.card_fin]

/-- O is all true ordinary labels. J injects only the ordinary owners
requiring a full-graph basis; the other owners have NO reserved prefix. -/
theorem incOrdinarySeatPlan {I J:Type*} [Fintype I] [Fintype J]
 (M:I→Nat) (jOwner:J↪I) {e k m d:Nat} (p0:Fin k)
 (fit:∀j,k≤M (jOwner j)) (me:m≤e) (dk:d+1≤k)
 (free:Fintype.card J≤e-m)
 (enough:e*k-m*(d+1)≤Fintype.card (Σi:I,Fin (M i))) :
 ∃occ:IncOrdCell e k m d↪(Σi:I,Fin (M i)),
 ∃color:(Σi:I,Fin (M i))→Fin k,
    (∀j p,color ⟨jOwner j,Fin.castLEEmb (fit j) p⟩=p) ∧
    (∀x,color (occ x)=x.val.2) := by
 classical
 let R:=J×Fin k
 let O:=Σi:I,Fin (M i)
 let pin:R↪O :=
   ⟨fun x=>⟨jOwner x.1,Fin.castLEEmb (fit x.1) x.2⟩,by
      intro x y h
      rcases x with ⟨x,u⟩
      rcases y with ⟨y,v⟩
      have hxy:x=y:=jOwner.injective (congrArg Sigma.fst h)
      subst y
      have huv:u.val=v.val:=congrArg (fun z:O=>z.2.val) h
      exact Prod.ext rfl (Fin.ext huv)⟩
 let idx:=Fintype.equivFin J
 let place:R↪IncOrdCell e k m d :=
   ⟨fun x=>⟨(⟨m+(idx x.1).val,by have hh:=(idx x.1).isLt;omega⟩,x.2),by
      change ¬(m+(idx x.1).val<m ∧ x.2.val<d+1); omega⟩,by
      intro x y h
      have hx:=congrArg (fun z:IncOrdCell e k m d=>z.val.1.val) h
      have hy:=congrArg (fun z:IncOrdCell e k m d=>z.val.2) h
      have hxy:(idx x.1).val=(idx y.1).val:=by change m+(idx x.1).val=m+(idx y.1).val at hx;omega
      exact Prod.ext (idx.injective (Fin.ext hxy)) hy⟩
 have hcard:Fintype.card R≤Fintype.card (IncOrdCell e k m d):=
   Fintype.card_le_of_injective place place.injective
 have cap:Fintype.card R+(Fintype.card (IncOrdCell e k m d)-Fintype.card R)≤Fintype.card O:=by
   rw [Nat.add_sub_of_le hcard,incOrdCell_card me dk]
   exact enough
 obtain ⟨occ,color,_,hp,hc⟩:=incSeatPinFill p0 pin (Function.Embedding.refl R) place
   Prod.snd (fun x=>x.val.2) (fun _=>rfl) cap
 exact ⟨occ,color,fun j p=>hp (j,p),hc⟩

#print axioms incOrdCell_card
#print axioms incOrdinarySeatPlan
end
end RectangularH3.FA2039S
