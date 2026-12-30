import FAV24SymbolicSeatRowsV42039
import FAV24SeatCardinality2039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace OwnerSystem2039
variable {a b r : ℕ} {D : OwnerSystem2039 a b r}

namespace PlacedReceiver
variable {g : Fin a} {ell : ℕ} {I : Type*}
variable (U : D.PlacedReceiver g ell I)
noncomputable section

/-- Actual transfer arms at one true placed mark. No projected rank is
a field; each arm is one original transfer index and true destination. -/
abbrev ArmsAt (x : I) :=
  {w:Fin (D.d (D.owner (U.placed x)))//D.dest ⟨U.placed x,w⟩=g}

def weight (x : I) : ℕ := 1+Fintype.card (U.ArmsAt x)

abbrev SeatMarks (s : Fin ell) := {x:I//U.seat x=s}
abbrev SeatTransfers (s : Fin ell) :=
  {p:D.Transfer//D.dest p=g ∧
    ∃x:I,U.reserved x=true ∧ U.placed x=p.1 ∧ U.seat x=s}
abbrev SeatTokens (s : Fin ell) := U.SeatMarks s⊕U.SeatTransfers s

/-- A nonempty actual arm at a placed mark forces that mark to be
reserved, because the allSent condition locates the SAME physical mark,
not a freely selected copy. -/
theorem armReserved (x : I) (w : U.ArmsAt x) : U.reserved x=true := by
  obtain ⟨y,hy,he⟩ := U.allSent ⟨U.placed x,w.val⟩ w.2
  have eq := U.placed.injective he
  rw [←eq]
  exact hy

def transferTokenFn (s : Fin ell) :
    (Σx:U.SeatMarks s,U.ArmsAt x.val) → U.SeatTransfers s :=
  fun z=>⟨⟨U.placed z.1.val,z.2.val⟩,z.2.2,
    z.1.val,U.armReserved z.1.val z.2,rfl,z.1.2⟩

theorem transferTokenInj (s : Fin ell) :
    Function.Injective (U.transferTokenFn s) := by
  intro x y h
  rcases x with ⟨x,w⟩
  rcases y with ⟨y,v⟩
  have hpair : (⟨U.placed x.val,w.val⟩ : D.Transfer)=⟨U.placed y.val,v.val⟩ :=
    congrArg Subtype.val h
  have eq : x=y := Subtype.ext (U.placed.injective (congrArg Sigma.fst hpair))
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp hpair).2))

theorem transferTokenSurj (s : Fin ell) :
    Function.Surjective (U.transferTokenFn s) := by
  rintro ⟨⟨u,w⟩,h,ex⟩
  obtain ⟨x,_,he,hs⟩ := ex
  change U.placed x=u at he
  subst u
  exact ⟨⟨⟨x,hs⟩,⟨w,h⟩⟩,rfl⟩

def transferTokenEquiv (s : Fin ell) :
    (Σx:U.SeatMarks s,U.ArmsAt x.val)≃U.SeatTransfers s :=
  Equiv.ofBijective (U.transferTokenFn s)
    ⟨U.transferTokenInj s,U.transferTokenSurj s⟩

theorem seatTokenMass [Fintype I] (s : Fin ell) :
    Fintype.card (U.SeatTokens s)=∑x:U.SeatMarks s,U.weight x.val := by
  classical
  rw [Fintype.card_sum,←Fintype.card_congr (U.transferTokenEquiv s),Fintype.card_sigma]
  unfold weight
  rw [Finset.sum_add_distrib]
  simp

/-- The actual non-fixed owner path lists all and only possible outside
row owners. Its tail is not a new free label set. -/
theorem tailOwnerExists {t : ℕ} (seq : Fin (t+1)≃{i:Fin a//i≠g})
    (own : Fin a) (notG : own≠g) (notPrev : own≠(seq 0).val) :
    ∃i:Fin t,(seq i.succ).val=own := by
  let j := seq.symm ⟨own,notG⟩
  have hj : (seq j).val=own := congrArg Subtype.val (seq.apply_symm_apply ⟨own,notG⟩)
  have hj0 : j≠0 := by
    intro eq
    rw [eq] at hj
    exact notPrev hj.symm
  have hpos : 0<j.val := by
    by_contra hn
    apply hj0
    apply Fin.ext
    change j.val=0
    omega
  let i : Fin t := ⟨j.val-1,by have h:=j.isLt;omega⟩
  have hi : i.succ=j := by
    apply Fin.ext
    change j.val-1+1=j.val
    omega
  exact ⟨i,by rw [hi];exact hj⟩

def ownerRowsTokenFn {t : ℕ} (seq : Fin (t+1)≃{i:Fin a//i≠g}) (s : Fin ell) :
    (Σi:Fin t,U.Rows (seq i.succ).val s) → U.SeatTokens s
| ⟨_,.inl x⟩ => .inl ⟨x.val,x.2.2⟩
| ⟨_,.inr p⟩ => .inr ⟨p.val,p.2.2⟩

theorem ownerRowsTokenInj {t : ℕ} (seq : Fin (t+1)≃{i:Fin a//i≠g}) (s : Fin ell) :
    Function.Injective (U.ownerRowsTokenFn seq s) := by
  intro x y h
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases x with x|x <;> rcases y with y|y
  · have eq : x.val=y.val := congrArg Subtype.val (Sum.inl_injective h)
    have ow : (seq i.succ).val=(seq j.succ).val := by
      rw [←x.2.1,←y.2.1,eq]
    have ij : i=j := by
      apply Fin.ext
      exact Nat.succ.inj (congrArg Fin.val (seq.injective (Subtype.ext ow)))
    subst j
    exact congrArg (Sigma.mk i) (congrArg Sum.inl (Subtype.ext eq))
  · have bad : (Sum.inl ⟨x.val,x.2.2⟩ : U.SeatTokens s)=.inr ⟨y.val,y.2.2⟩ := h
    cases bad
  · have bad : (Sum.inr ⟨x.val,x.2.2⟩ : U.SeatTokens s)=.inl ⟨y.val,y.2.2⟩ := h
    cases bad
  · have eq : x.val=y.val := congrArg Subtype.val (Sum.inr_injective h)
    have ow : (seq i.succ).val=(seq j.succ).val := by
      rw [←x.2.1,←y.2.1,eq]
    have ij : i=j := by
      apply Fin.ext
      exact Nat.succ.inj (congrArg Fin.val (seq.injective (Subtype.ext ow)))
    subst j
    exact congrArg (Sigma.mk i) (congrArg Sum.inr (Subtype.ext eq))

theorem ownerRowsTokenSurj {t : ℕ} (seq : Fin (t+1)≃{i:Fin a//i≠g})
    (outside : ∀x:I,D.owner (U.placed x)≠g ∧ D.owner (U.placed x)≠(seq 0).val)
    (s : Fin ell) : Function.Surjective (U.ownerRowsTokenFn seq s) := by
  intro z
  rcases z with z|z
  · obtain ⟨i,hi⟩ := tailOwnerExists seq _ (outside z.val).1 (outside z.val).2
    exact ⟨⟨i,.inl ⟨z.val,hi.symm,z.2⟩⟩,rfl⟩
  · obtain ⟨x,_,he,_⟩ := z.2.2
    obtain ⟨i,hi⟩ := tailOwnerExists seq _ (outside x).1 (outside x).2
    have eq : D.owner z.val.1=(seq i.succ).val := by rw [←he,hi]
    exact ⟨⟨i,.inr ⟨z.val,eq,z.2⟩⟩,rfl⟩

/-- Exact total number of actual original ordinary+transfer rows at a
seat. This is the bridge from balanced finite placement to true prefix
counts; no receiver matrix rank needs individual verification. -/
theorem ownerRowsMass [Fintype I] {t : ℕ} (seq : Fin (t+1)≃{i:Fin a//i≠g})
    (outside : ∀x:I,D.owner (U.placed x)≠g ∧ D.owner (U.placed x)≠(seq 0).val)
    (s : Fin ell) :
    (∑i:Fin t,Fintype.card (U.Rows (seq i.succ).val s))=
      ∑x:U.SeatMarks s,U.weight x.val := by
  classical
  rw [←Fintype.card_sigma]
  let eq := Equiv.ofBijective (U.ownerRowsTokenFn seq s)
    ⟨U.ownerRowsTokenInj seq s,U.ownerRowsTokenSurj seq outside s⟩
  rw [Fintype.card_congr eq,U.seatTokenMass]

end
end PlacedReceiver
end OwnerSystem2039
#print axioms OwnerSystem2039.PlacedReceiver.seatTokenMass
#print axioms OwnerSystem2039.PlacedReceiver.ownerRowsMass
end RectangularH3.FA2039S
