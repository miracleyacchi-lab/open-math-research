import FAV24SymbolicSeatMassV62039

open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a r ell : ℕ} {U I : Type*} [Fintype U]

/-- Actual placed evals for arbitrary literal original correction index
U, e.g. normal transfer subtype plus special deleted directed pairs.
Completeness uses the SAME true eval mark, not a free projected copy. -/
structure HybridPlacement2039 (eval : U→Fin r) (dest : U→Fin a) (g : Fin a) where
  placed : I↪Fin r
  seat : I→Fin ell
  reserved : I→Bool
  allSent : ∀u:U,dest u=g→∃x:I,reserved x=true ∧ placed x=eval u

namespace HybridPlacement2039
variable {eval : U→Fin r} {dest : U→Fin a} {g : Fin a}
variable (P : HybridPlacement2039 (ell:=ell) (I:=I) eval dest g)

abbrev ArmsAt (x : I) := {u:U//dest u=g ∧ eval u=P.placed x}
def weight (x:I) : ℕ := 1+Fintype.card (P.ArmsAt x)
abbrev SeatMarks (s:Fin ell) := {x:I//P.seat x=s}
abbrev SeatArms (s:Fin ell) := {u:U//dest u=g ∧ ∃x:I,P.reserved x=true ∧ P.placed x=eval u ∧ P.seat x=s}
abbrev SeatTokens (s:Fin ell) := P.SeatMarks s⊕P.SeatArms s

theorem armReserved (x:I) (u:P.ArmsAt x) : P.reserved x=true := by
  obtain ⟨y,hy,he⟩ := P.allSent u.val u.2.1
  have eq : y=x := P.placed.injective (he.trans u.2.2)
  exact eq ▸ hy

def transferTokenFn (s:Fin ell) : (Σx:P.SeatMarks s,P.ArmsAt x.val)→P.SeatArms s :=
  fun z=>⟨z.2.val,z.2.2.1,z.1.val,P.armReserved z.1.val z.2,z.2.2.2.symm,z.1.2⟩

theorem transferTokenInj (s:Fin ell) : Function.Injective (P.transferTokenFn s) := by
  intro x y he
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  have huv : u.val=v.val := congrArg Subtype.val he
  have hxy : x=y := Subtype.ext (P.placed.injective (u.2.2.symm.trans ((congrArg eval huv).trans v.2.2)))
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext huv)

theorem transferTokenSurj (s:Fin ell) : Function.Surjective (P.transferTokenFn s) := by
  rintro ⟨u,ht,ex⟩
  obtain ⟨x,_,he,hs⟩ := ex
  exact ⟨⟨⟨x,hs⟩,⟨u,ht,he.symm⟩⟩,rfl⟩

def transferTokenEquiv (s:Fin ell) : (Σx:P.SeatMarks s,P.ArmsAt x.val)≃P.SeatArms s :=
  Equiv.ofBijective (P.transferTokenFn s) ⟨P.transferTokenInj s,P.transferTokenSurj s⟩

theorem seatTokenMass [Fintype I] (s:Fin ell) :
    Fintype.card (P.SeatTokens s)=∑x:P.SeatMarks s,P.weight x.val := by
  classical
  rw [Fintype.card_sum,←Fintype.card_congr (P.transferTokenEquiv s),Fintype.card_sigma]
  unfold weight
  rw [Finset.sum_add_distrib]
  simp

abbrev Rows (owner : Fin r→Fin a) (o : Fin a) (s : Fin ell) :=
  {x:I//owner (P.placed x)=o ∧ P.seat x=s}⊕{u:U//owner (eval u)=o ∧ dest u=g ∧
    ∃x:I,P.reserved x=true ∧ P.placed x=eval u ∧ P.seat x=s}

/-- Exact owner and seat filters, retaining the actual correction label. -/
def ownerTokenFn (owner : Fin r→Fin a) {t:ℕ} (seq:Fin(t+1)≃{i:Fin a//i≠g}) (s:Fin ell) :
    (Σi:Fin t,P.Rows owner (seq i.succ).val s)→P.SeatTokens s
  | ⟨_,.inl x⟩ => .inl ⟨x.val,x.2.2⟩
  | ⟨_,.inr u⟩ => .inr ⟨u.val,u.2.2⟩

theorem ownerTokenInj (owner : Fin r→Fin a) {t:ℕ} (seq:Fin(t+1)≃{i:Fin a//i≠g}) (s:Fin ell) :
    Function.Injective (P.ownerTokenFn owner seq s) := by
  intro x y h
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases x with x|x <;> rcases y with y|y
  · have eq:x.val=y.val := congrArg Subtype.val (Sum.inl_injective h)
    have ow:(seq i.succ).val=(seq j.succ).val := by rw [←x.2.1,←y.2.1,eq]
    have ij:i=j := Fin.ext (Nat.succ.inj (congrArg Fin.val (seq.injective (Subtype.ext ow))))
    subst j
    exact congrArg (Sigma.mk i) (congrArg Sum.inl (Subtype.ext eq))
  · have bad : (Sum.inl ⟨x.val,x.2.2⟩ : P.SeatTokens s)=.inr ⟨y.val,y.2.2⟩ := h
    cases bad
  · have bad : (Sum.inr ⟨x.val,x.2.2⟩ : P.SeatTokens s)=.inl ⟨y.val,y.2.2⟩ := h
    cases bad
  · have eq:x.val=y.val := congrArg Subtype.val (Sum.inr_injective h)
    have ow:(seq i.succ).val=(seq j.succ).val := by rw [←x.2.1,←y.2.1,eq]
    have ij:i=j := Fin.ext (Nat.succ.inj (congrArg Fin.val (seq.injective (Subtype.ext ow))))
    subst j
    exact congrArg (Sigma.mk i) (congrArg Sum.inr (Subtype.ext eq))

theorem ownerTokenSurj (owner : Fin r→Fin a) {t:ℕ} (seq:Fin(t+1)≃{i:Fin a//i≠g})
    (outside : ∀x:I,owner (P.placed x)≠g ∧ owner (P.placed x)≠(seq 0).val)
    (s:Fin ell) : Function.Surjective (P.ownerTokenFn owner seq s) := by
  intro z
  rcases z with z|z
  · obtain ⟨i,hi⟩ := OwnerSystem2039.PlacedReceiver.tailOwnerExists seq _ (outside z.val).1 (outside z.val).2
    exact ⟨⟨i,.inl ⟨z.val,hi.symm,z.2⟩⟩,rfl⟩
  · obtain ⟨x,_,he,_⟩ := z.2.2
    obtain ⟨i,hi⟩ := OwnerSystem2039.PlacedReceiver.tailOwnerExists seq _ (outside x).1 (outside x).2
    have eq : owner (eval z.val)=(seq i.succ).val := by rw [←he,hi]
    exact ⟨⟨i,.inr ⟨z.val,eq,z.2⟩⟩,rfl⟩

theorem ownerRowsMass [Fintype I] (owner : Fin r→Fin a) {t:ℕ} (seq:Fin(t+1)≃{i:Fin a//i≠g})
    (outside : ∀x:I,owner (P.placed x)≠g ∧ owner (P.placed x)≠(seq 0).val)
    (s:Fin ell) : (∑i:Fin t,Fintype.card (P.Rows owner (seq i.succ).val s))=
      ∑x:P.SeatMarks s,P.weight x.val := by
  classical
  rw [←Fintype.card_sigma]
  let eq := Equiv.ofBijective (P.ownerTokenFn owner seq s)
    ⟨P.ownerTokenInj owner seq s,P.ownerTokenSurj owner seq outside s⟩
  rw [Fintype.card_congr eq,P.seatTokenMass]

#print axioms seatTokenMass
#print axioms ownerRowsMass
end HybridPlacement2039
end
end RectangularH3.FA2039S
