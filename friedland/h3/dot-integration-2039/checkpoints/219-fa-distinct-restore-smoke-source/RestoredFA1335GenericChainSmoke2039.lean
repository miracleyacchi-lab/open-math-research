import SelectedActualFA1335GenericGeometryC2039

/-! SOURCE ONLY distinct-directory restore smoke. This exact original
    theorem signature is copied from FAV24CommonGrid2039.lean; the proof
    is only an alias of the imported accepted original theorem. No old
    generic proof is recomputed or any geometric claim enlarged. -/
open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]
theorem restored_grid_of_actual_receiver_witnesses2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (noFix : ∀i,next i≠i)
    (l u : Q→Fin r) (same : ∀q,owner (l q)=owner (u q))
    (s e : P→Fin r) (m : P→Fin b→Fin r)
    (src : P→Fin b→Bool) (q0 : P→Q) (qs : P→Fin b→Q) (dest : P→Fin a)
    (hl0 : ∀p,l (q0 p)=s p)
    (hls : ∀p i,src p i=true→l (qs p i)=m p i)
    (hu0 : ∀p,u (q0 p)=e p)
    (hus : ∀p i,src p i=true→u (qs p i)=e p)
    (nextOwner : ∀p i,src p i=false→ owner (m p i)=next (owner (e p)))
    (G : ℕ) (hG : 0<G) (group : Fin r→H) (center : H→ℂ)
    (inj : Function.Injective center)
    (α β : Fin r→ℕ) (A B : P→ℕ) (v : Fin r→Fin a→ℂ)
    (bd : ∀q,l q≠u q→group (l q)=group (u q)→β (l q)≠β (u q))
    (sameOrder : ∀q p,cofactorIndexSupport2039 src q0 qs q p→l q≠u q→
      group (l q)=group (u q)→ A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)))
    (crossOrder : ∀q p,cofactorIndexSupport2039 src q0 qs q p→
      group (l q)≠group (u q)→A p<B p+G+min (α (l q)) (α (u q))) :
    let L := packetLeadRow2039 owner next l u group α β A B v
    let tag := physicalColumnOwner2039 (b:=b) (c:=c) owner next l dest
    (∀i q p,i≠dest p→cofactorIndexSupport2039 src q0 qs q p→L i q p=0) →
    (∀g,∃Y : Fin r→Fin b→ℂ,∃Z : Fin r→Fin c→ℂ,
      Function.Surjective (receiverBlock2039
        (physicalMatrix2039 owner next l u Y Z L s m src q0 qs) tag g).mulVec) →
    GridSpan a b c r :=
  grid_of_actual_receiver_witnesses2039 owner next noFix l u same s e m src q0 qs dest
    hl0 hls hu0 hus nextOwner G hG group center inj α β A B v bd sameOrder crossOrder

#check @grid_of_actual_receiver_witnesses2039
#check @restored_grid_of_actual_receiver_witnesses2039
#print axioms grid_of_actual_receiver_witnesses2039
#print axioms restored_grid_of_actual_receiver_witnesses2039
end
end RectangularH3.FA2039S
