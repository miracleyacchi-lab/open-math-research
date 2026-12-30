import FAV24IncidenceRingDefs2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : Nat} (P:IncPlan a b r)
variable {R S : Type*} [CommRing R] [CommRing S]

theorem incLocalAR_map (f:R→+*S) (Y:Fin r→Fin b→R) (i:Fin a) (j:Fin (P.M i)) :
 (incLocalAR P Y i j).map f=incLocalAR P (fun t k=>f (Y t k)) i j := by
 classical
 ext row k
 change f (incLocalAR P Y i j row k)=incLocalAR P (fun t k=>f (Y t k)) i j row k
 unfold incLocalAR
 generalize (P.piv i).symm k=key
 rcases key with h|⟨g,tag⟩
 · rfl
 · rcases tag with uu|h
   · cases uu
     change f (if row.1=g then Y (incPoint P i j) row.2 else 0) =
       if row.1=g then f (Y (incPoint P i j) row.2) else 0
     by_cases he:row.1=g <;> simp [he]
   · change f (if row.1=g then Y (incPoint P g.val h) row.2 else 0) =
       if row.1=g then f (Y (incPoint P g.val h) row.2) else 0
     by_cases he:row.1=g <;> simp [he]

theorem incLocalFR_map (f:R→+*S) (Z:Fin r→Fin c→R) (i:Fin a) (j:Fin (P.M i)) :
 (incLocalFR P Z i j).map f=incLocalFR P (fun t k=>f (Z t k)) i j := by
 classical
 ext t row
 change f (incLocalFR P Z i j t row)=incLocalFR P (fun t k=>f (Z t k)) i j t row
 by_cases he:t.1=row.1.val ∧ t.2.1=row.2 <;> simp [incLocalFR,he]

theorem incLocalCR_map (f:R→+*S) (Z:Fin r→Fin c→R) (i:Fin a) (j:Fin (P.M i)) :
 (incLocalCR P Z i j).map f=incLocalCR P (fun t k=>f (Z t k)) i j := by
 classical
 ext col k
 change f (incLocalCR P Z i j col k)=incLocalCR P (fun t v=>f (Z t v)) i j col k
 unfold incLocalCR
 generalize (P.piv i).symm k=key
 rcases key with h|⟨g,tag⟩
 · change f (if col=Sum.inr ⟨i,j,(P.split i j) (.inl h)⟩ then 1 else 0) =
     if col=Sum.inr ⟨i,j,(P.split i j) (.inl h)⟩ then 1 else 0
   by_cases he:col=Sum.inr ⟨i,j,(P.split i j) (.inl h)⟩ <;> simp [he]
 · rcases tag with uu|h
   · cases uu
     change f (if col=Sum.inl (incPoint P i j,Sum.inl g.val) then 1 else 0) =
       if col=Sum.inl (incPoint P i j,Sum.inl g.val) then 1 else 0
     by_cases he:col=Sum.inl (incPoint P i j,Sum.inl g.val) <;> simp [he]
   · rcases col with ar|q
     · rcases ar with ⟨t,arm⟩
       rcases arm with x|x
       · change f 0=0
         exact map_zero f
       · rcases x with y|w
         · change f 0=0
           exact map_zero f
         · change f (if t=incPoint P g.val h then Z (incPoint P i j) w else 0)=
             if t=incPoint P g.val h then f (Z (incPoint P i j) w) else 0
           by_cases he:t=incPoint P g.val h <;> simp [he]
     · change f 0=0
       exact map_zero f

theorem incTailVectorR_map (f:R→+*S) (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) :
 (fun col=>f (incTailVectorR P (c:=c) (R:=R) i j h col))=
    incTailVectorR P (c:=c) (R:=S) i j h := by
 classical
 funext col
 by_cases he:col=Sum.inr ⟨i,j,(P.split i j) (.inr h)⟩ <;> simp [incTailVectorR,he]

theorem incTailLocalR_map (f:R→+*S) (Y:Fin r→Fin b→R)
 (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) :
 (fun row=>f (incTailLocalR P Y i j h row))=
    incTailLocalR P (fun t k=>f (Y t k)) i j h := rfl

theorem incSpecialPairsR_map (f:R→+*S) (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
 (incSpecialPairsR P Y Z).map f =
    incSpecialPairsR P (fun t k=>f (Y t k)) (fun t k=>f (Z t k)) := by
 classical
 ext t q
 change f (incSpecialPairsR P Y Z t q)=
   incSpecialPairsR P (fun t k=>f (Y t k)) (fun t k=>f (Z t k)) t q
 by_cases he:0<P.d q.1 ∧ t.1=P.special q.1 <;> simp [incSpecialPairsR,he]

theorem incFullColsR_map (f:R→+*S) (Z:Fin r→Fin c→R) :
 (incFullColsR P Z).map f=incFullColsR P (fun t k=>f (Z t k)) := by
 ext t p
 exact congrFun (congrFun (incLocalFR_map P f Z p.1 p.2.1) t) p.2.2

theorem incBaseXR_map (f:R→+*S) :
 (fun t i=>f (incBaseXR (R:=R) P t i))=incBaseXR (R:=S) P := by
 classical
 funext t i
 by_cases he:i=incOwner P t <;> simp [incBaseXR,he]

#print axioms incLocalAR_map
#print axioms incLocalCR_map
#print axioms incSpecialPairsR_map
end
end RectangularH3.FA2039S
