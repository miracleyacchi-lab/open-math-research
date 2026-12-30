import FAV24SymbolicReceiverV32039

namespace RectangularH3.FA2039S
open RectangularH3

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

/-- One actual placed receiver's labels and real third-axis seats,
without any rank or independently projected row data. The reserved
predicate retains exactly the original whole active packets. -/
structure PlacedReceiver (g : Fin a) (ell : ℕ) (I : Type*) where
  placed : I↪Fin r
  seat : I → Fin ell
  reserved : I → Bool
  allSent : ∀p:D.Transfer,D.dest p=g→
    ∃x,reserved x=true ∧ placed x=p.1
  oneEvalPerGroupSeat : ∀x y,reserved x=true → reserved y=true→
    D.group (placed x)=D.group (placed y) → seat x=seat y → x=y
  reservedVsFiller : ∀x y,reserved x=true → reserved y=false→
    D.group (placed x)≠D.group (placed y)

namespace PlacedReceiver
variable {D} {g : Fin a} {ell : ℕ} {I : Type*}
variable (U : D.PlacedReceiver g ell I)

/-- Actual ordinary row types: one per real placed label at this exact
owner and seat. -/
abbrev Ordinary (own : Fin a) (s : Fin ell) :=
  {x:I//D.owner (U.placed x)=own ∧ U.seat x=s}

/-- Actual transfer row types: the true global transfer p, whose exact
recipient and eval mark are in this actual reserved seat. No new row
can be introduced independently of its original transfer label. -/
abbrev Transfer (own : Fin a) (s : Fin ell) :=
  {p:D.Transfer//D.owner p.1=own ∧ D.dest p=g ∧
    ∃x:I,U.reserved x=true ∧ U.placed x=p.1 ∧ U.seat x=s}

abbrev Rows (own : Fin a) (s : Fin ell) := U.Ordinary own s⊕U.Transfer own s

/-- Enumerate exact finite row types, not rank witnesses. -/
def rowEnum [Fintype I] (own : Fin a) (s : Fin ell) :
    Fin (Fintype.card (U.Rows own s))≃U.Rows own s :=
  (Fintype.equivFin _).symm

def rowCode (own prev : Fin a) (hn : D.next own=prev) (s : Fin ell) :
    U.Rows own s → D.RowCode g own prev
| .inl x => .ordinary (Fin.cast (congrArg D.M x.2.1) (D.ownerPos (U.placed x.val)))
| .inr p => .transfer p.val p.2.1 hn p.2.2.1

private theorem mark_owner_cast {u : Fin r} {i : Fin a} (h:D.owner u=i) :
    D.mark i (Fin.cast (congrArg D.M h) (D.ownerPos u))=u := by
  subst i
  change D.labels (D.labels.symm u)=u
  exact D.labels.apply_symm_apply u

theorem rowEvalSeat (c : ℕ) (own prev : Fin a) (hn : D.next own=prev)
    (s : Fin ell) (v : U.Rows own s) :
    ∃x:I,U.placed x=(D.rowData c (U.rowCode own prev hn s v)).1 ∧ U.seat x=s := by
  rcases v with v|p
  · refine ⟨v.val,?_,v.2.2⟩
    change U.placed v.val=
      D.mark own (Fin.cast (congrArg D.M v.2.1) (D.ownerPos (U.placed v.val)))
    exact (mark_owner_cast v.2.1).symm
  · obtain ⟨x,_,he,hs⟩ := p.2.2.2
    have read (v : D.Transfer) {g' i f : Fin a}
        (ho : D.owner v.1=i) (hf : D.next i=f) (hg : D.dest v=g') :
        (D.rowData c (.transfer v ho hf hg : D.RowCode g' i f)).1=v.1 := by
      subst i f g'
      rfl
    exact ⟨x,he.trans (read p.val p.2.1 hn p.2.2.1).symm,hs⟩

/-- Every transfer evaluation has exactly one actual reserved label in
this seat. The physical placed embedding is the reason, not an arbitrary
choice of a new mark. -/
theorem transferEval_unique (own : Fin a) (s : Fin ell)
    (p : U.Transfer own s) (x y : I) (hx : U.placed x=p.val.1)
    (hy : U.placed y=p.val.1) : x=y :=
  U.placed.injective (hx.trans hy.symm)

/-- If two real transfer row eval marks lie in the same packet and
seat, they have the identical evaluation position. Different chosen
kernel coordinates at that eval remain distinct actual columns. -/
theorem samePacketTransferEval (own : Fin a) (s : Fin ell) (p q : U.Transfer own s)
    (same : D.group p.val.1=D.group q.val.1) : p.val.1=q.val.1 := by
  obtain ⟨x,hx,ex,sx⟩ := p.2.2.2
  obtain ⟨y,hy,ey,sy⟩ := q.2.2.2
  have hg : D.group (U.placed x)=D.group (U.placed y) := by rw [ex,ey];exact same
  have hs : U.seat x=U.seat y := sx.trans sy.symm
  have eq := U.oneEvalPerGroupSeat x y hx hy hg hs
  exact ex.symm.trans ((congrArg U.placed eq).trans ey)

/-- A transferred eval packet cannot contain an ordinary filler label
in the same or any other seat, since the original group is reserved
whole. This is the essential cross-group support exclusion. -/
theorem noTransferVsFillerPacket (own : Fin a) (s : Fin ell) (p : U.Transfer own s)
    (x : I) (hx : U.reserved x=false) : D.group p.val.1≠D.group (U.placed x) := by
  obtain ⟨y,hy,ey,_⟩ := p.2.2.2
  rw [←ey]
  exact U.reservedVsFiller y x hy hx

/-- When a packet contributes a true transfer into a seat, the only
ordinary row of that packet that can be in the same seat is the exact
same evaluation mark. A filler from that packet is forbidden by whole
group reservation. -/
theorem samePacketOrdinaryTransferEval (own : Fin a) (s : Fin ell)
    (v : U.Ordinary own s) (p : U.Transfer own s)
    (same : D.group (U.placed v.val)=D.group p.val.1) :
    U.placed v.val=p.val.1 := by
  obtain ⟨x,hx,ex,sx⟩ := p.2.2.2
  have hg : D.group (U.placed x)=D.group (U.placed v.val) := by
    rw [ex]
    exact same.symm
  have hv : U.reserved v.val=true := by
    by_contra hn
    have falseV : U.reserved v.val=false := by
      cases h:U.reserved v.val <;> simp_all
    exact U.reservedVsFiller x v.val hx falseV hg
  have hs : U.seat x=U.seat v.val := sx.trans v.2.2.symm
  have eq := U.oneEvalPerGroupSeat x v.val hx hv hg hs
  exact (congrArg U.placed eq).symm.trans ex

end PlacedReceiver
end
end OwnerSystem2039
#print axioms OwnerSystem2039.PlacedReceiver.rowEvalSeat
#print axioms OwnerSystem2039.PlacedReceiver.samePacketTransferEval
#print axioms OwnerSystem2039.PlacedReceiver.noTransferVsFillerPacket
#print axioms OwnerSystem2039.PlacedReceiver.samePacketOrdinaryTransferEval
end RectangularH3.FA2039S
