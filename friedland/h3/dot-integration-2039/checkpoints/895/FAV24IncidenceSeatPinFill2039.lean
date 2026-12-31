import FAV24SeatFill2039
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

def incSeatSplit {U C:Type*} (place:U↪C) :
 U⊕{x:C//x∉Set.range place}≃C := by
 classical
 let f:U⊕{x:C//x∉Set.range place}→C:=Sum.elim place Subtype.val
 have hi:Function.Injective f:=by
   intro x y h
   rcases x with x|x <;> rcases y with y|y
   · exact congrArg Sum.inl (place.injective h)
   · exact False.elim (y.property ⟨x,h⟩)
   · exact False.elim (x.property ⟨y,h.symm⟩)
   · exact congrArg Sum.inr (Subtype.ext h)
 have hs:Function.Surjective f:=by
   intro x
   by_cases h:x∈Set.range place
   · obtain ⟨u,rfl⟩:=h
     exact ⟨.inl u,rfl⟩
   · exact ⟨.inr ⟨x,h⟩,rfl⟩
 exact Equiv.ofBijective f ⟨hi,hs⟩

@[simp] theorem incSeatSplit_used {U C:Type*} (place:U↪C) (u:U) :
 incSeatSplit place (.inl u)=place u:=rfl
@[simp] theorem incSeatSplit_free {U C:Type*} (place:U↪C) (x:{x:C//x∉Set.range place}) :
 incSeatSplit place (.inr x)=x.val:=rfl

/-- Input pin is full reserved-label injection; used only uses a subset at
actual occupied cells. Even unused pins remain excluded from filler. -/
theorem incSeatPinFill {O R U C:Type*} [Fintype O] [Fintype R] [Fintype U] [Fintype C]
 {k:Nat} (p0:Fin k) (pin:R↪O) (used:U↪R) (place:U↪C)
 (rcolor:R→Fin k) (ccolor:C→Fin k)
 (hcolor:∀u,ccolor (place u)=rcolor (used u))
 (cap:Fintype.card R+(Fintype.card C-Fintype.card U)≤Fintype.card O) :
 ∃occupy:C↪O,∃color:O→Fin k,
   (∀u,occupy (place u)=pin (used u)) ∧
   (∀r,color (pin r)=rcolor r) ∧
   (∀x,color (occupy x)=ccolor x) := by
 classical
 let CF:={x:C//x∉Set.range place}
 let OF:={x:O//x∉Set.range pin}
 have hC:Fintype.card CF=Fintype.card C-Fintype.card U:=by
   dsimp [CF]
   rw [Fintype.card_subtype_compl (fun x:C=>x∈Set.range place),Fintype.card_range]
 have hO:Fintype.card OF=Fintype.card O-Fintype.card R:=by
   dsimp [OF]
   rw [Fintype.card_subtype_compl (fun x:O=>x∈Set.range pin),Fintype.card_range]
 have fit:Fintype.card CF≤Fintype.card OF:=by rw [hC,hO];omega
 let fill0:CF↪OF:=(Fintype.equivFin CF).toEmbedding.trans
   ((Fin.castLEEmb fit).trans (Fintype.equivFin OF).symm.toEmbedding)
 let fill:CF↪O:=fill0.trans ⟨Subtype.val,Subtype.val_injective⟩
 have apart:∀(x:CF) (r:R),fill x≠pin r:=fun x r he=>(fill0 x).property ⟨r,he.symm⟩
 let all:U⊕CF↪O:=combinedPlaced2039 (used.trans pin) fill (fun x u=>apart x (used u))
 let occ:C↪O:=(incSeatSplit place).symm.toEmbedding.trans all
 have hused:∀u,occ (place u)=pin (used u):=by
   intro u
   change all ((incSeatSplit place).symm (place u))=pin (used u)
   rw [←incSeatSplit_used place u,Equiv.symm_apply_apply]
   rfl
 have hfree:∀x:CF,occ x.val=fill x:=by
   intro x
   change all ((incSeatSplit place).symm x.val)=fill x
   rw [←incSeatSplit_free place x,Equiv.symm_apply_apply]
   rfl
 let col0:O→Fin k:=Function.extend fill (fun x=>ccolor x.val) (fun _=>p0)
 let color:O→Fin k:=Function.extend pin rcolor col0
 have colpin:∀r,color (pin r)=rcolor r:=fun r=>pin.injective.extend_apply _ _ _
 refine ⟨occ,color,hused,colpin,?_⟩
 intro x
 by_cases hx:x∈Set.range place
 · obtain ⟨u,rfl⟩:=hx
   rw [hused,colpin]
   exact (hcolor u).symm
 · let y:CF:=⟨x,hx⟩
   change color (occ y.val)=ccolor y.val
   rw [hfree]
   have hout:fill y∉Set.range pin:=by
     rintro ⟨r,he⟩
     exact apart y r he.symm
   change Function.extend pin rcolor col0 (fill y)=ccolor y.val
   rw [Function.extend_apply' _ _ _ hout]
   exact fill.injective.extend_apply _ _ _

#print axioms incSeatSplit
#print axioms incSeatPinFill
end
end RectangularH3.FA2039S
