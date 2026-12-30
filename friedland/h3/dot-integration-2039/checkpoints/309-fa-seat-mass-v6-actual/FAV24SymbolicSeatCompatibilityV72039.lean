import FAV24SymbolicSeatMassV62039
import FAV24LocalSeatCompatibility2039

namespace RectangularH3.FA2039S
namespace OwnerSystem2039
variable {a b r : ℕ} {D : OwnerSystem2039 a b r}

namespace PlacedReceiver
variable {g : Fin a} {ell : ℕ} {I : Type*}
variable (U : D.PlacedReceiver g ell I)
noncomputable section

def rowLabel {own : Fin a} {s : Fin ell} : U.Rows own s → Fin r
| .inl x => U.placed x.val
| .inr p => p.val.1

theorem rowLabelOwner {own : Fin a} {s : Fin ell} (x : U.Rows own s) :
    D.owner (U.rowLabel x)=own := by
  rcases x with x|x
  · exact x.2.1
  · exact x.2.1

def rowOwnerPos {own : Fin a} {s : Fin ell} (x : U.Rows own s) : Fin (D.M own) :=
  Fin.cast (congrArg D.M (U.rowLabelOwner x)) (D.ownerPos (U.rowLabel x))

theorem rowOwnerPos_mark {own : Fin a} {s : Fin ell} (x : U.Rows own s) :
    D.mark own (U.rowOwnerPos x)=U.rowLabel x := by
  have h := U.rowLabelOwner x
  unfold rowOwnerPos
  -- Avoid dependent substitution of the original row type: move only a
  -- separate owner label, preserving the exact physical global mark.
  have transport {v:Fin r} {i:Fin a} (hv:D.owner v=i) :
      D.mark i (Fin.cast (congrArg D.M hv) (D.ownerPos v))=v := by
    subst i
    exact D.labels.apply_symm_apply v
  exact transport h

def rowPacketPos {own : Fin a} {s : Fin ell} (x : U.Rows own s) :=
  (D.partitions own).coords.symm (U.rowOwnerPos x)

def rowArm {own : Fin a} {s : Fin ell} (x : U.Rows own s) : Unit⊕Fin (D.d own) :=
  match x with
  | .inl _ => .inl ()
  | .inr p => .inr (Fin.cast (congrArg D.d p.2.1) p.val.2)

def rowLocalCode {own : Fin a} {s : Fin ell} (x : U.Rows own s) :
    (D.partitions own).LocalCode :=
  ⟨(U.rowPacketPos x).1,(U.rowPacketPos x).2,U.rowArm x⟩

theorem rowLocalEval {own : Fin a} {s : Fin ell} (x : U.Rows own s) :
    (D.partitions own).rowEval (U.rowLocalCode x)=U.rowOwnerPos x := by
  change (D.partitions own).coords ((D.partitions own).coords.symm (U.rowOwnerPos x))=_
  exact Equiv.apply_symm_apply _ _

theorem rowLocalGroup {own : Fin a} {s : Fin ell} (x : U.Rows own s) :
    D.group (U.rowLabel x)=⟨own,(U.rowLocalCode x).1⟩ := by
  rw [←U.rowOwnerPos_mark x,←U.rowLocalEval x]
  exact D.group_mark own _ _

theorem rowLocalCodeInj {own : Fin a} {s : Fin ell} :
    Function.Injective (U.rowLocalCode (own:=own) (s:=s)) := by
  intro x y h
  have ev : U.rowLabel x=U.rowLabel y := by
    rw [←U.rowOwnerPos_mark x,←U.rowOwnerPos_mark y,
      ←U.rowLocalEval x,←U.rowLocalEval y,h]
  have arm : U.rowArm x=U.rowArm y :=
    congrArg (fun z:(D.partitions own).LocalCode=>z.2.2) h
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl (Subtype.ext (U.placed.injective ev))
  · have bad : (Sum.inl () : Unit⊕Fin (D.d own))=.inr (Fin.cast (congrArg D.d y.2.1) y.val.2) := arm
    cases bad
  · have bad : (Sum.inr (Fin.cast (congrArg D.d x.2.1) x.val.2) : Unit⊕Fin (D.d own))=.inl () := arm
    cases bad
  · apply congrArg Sum.inr
    apply Subtype.ext
    rcases x with ⟨⟨u,w⟩,hx⟩
    rcases y with ⟨⟨v,z⟩,hy⟩
    change u=v at ev
    subst v
    have h' : Fin.cast (congrArg D.d hx.1) w=
        Fin.cast (congrArg D.d hy.1) z := Sum.inr_injective arm
    have hv : w.val=z.val := congrArg (fun t:Fin (D.d own)=>t.val) h'
    have eq : w=z := Fin.ext hv
    subst z
    rfl

/-- The packet grouping condition is exactly the reserved-seat
incidence already established from whole-group reservation. -/
theorem rowLocalOneEval {own : Fin a} {s : Fin ell} (x y : U.Rows own s)
    (groupEq : (U.rowLocalCode x).1=(U.rowLocalCode y).1) :
    (D.partitions own).rowEval (U.rowLocalCode x)=
      (D.partitions own).rowEval (U.rowLocalCode y) ∨
      (D.partitions own).ordinaryCode (U.rowLocalCode x) ∧
        (D.partitions own).ordinaryCode (U.rowLocalCode y) := by
  have hg : D.group (U.rowLabel x)=D.group (U.rowLabel y) := by
    rw [U.rowLocalGroup,U.rowLocalGroup,groupEq]
  have ofEq : U.rowLabel x=U.rowLabel y →
      (D.partitions own).rowEval (U.rowLocalCode x)=
        (D.partitions own).rowEval (U.rowLocalCode y) := by
    intro he
    have eq : D.mark own ((D.partitions own).rowEval (U.rowLocalCode x))=
        D.mark own ((D.partitions own).rowEval (U.rowLocalCode y)) := by
      rw [U.rowLocalEval,U.rowLocalEval,U.rowOwnerPos_mark,U.rowOwnerPos_mark,he]
    exact eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective eq)).2
  rcases x with x|x <;> rcases y with y|y
  · right
    exact ⟨⟨(),rfl⟩,⟨(),rfl⟩⟩
  · left
    exact ofEq (U.samePacketOrdinaryTransferEval own s x y hg)
  · left
    exact ofEq (U.samePacketOrdinaryTransferEval own s y x hg.symm).symm
  · left
    exact ofEq (U.samePacketTransferEval own s x y hg)

/-- Preserve the actual local recipe, including the dependent source
owner/successor and selected coordinate. Only true casts are involved. -/
theorem rowLocalRecipe (c : ℕ) (own prev : Fin a) (hn : D.next own=prev)
    (s : Fin ell) (x : U.Rows own s) :
    (D.rowData c (U.rowCode own prev hn s x)).2.1 =
      (D.partitions own).codeRecipe (by rw [←hn];exact D.sizeEq own) (U.rowLocalCode x) := by
  rcases x with x|p
  · change SlotRecipe2039.single (U.rowOwnerPos (.inl x))=_
    unfold OwnerPacketPartition2039.codeRecipe
    rw [show (U.rowLocalCode (.inl x : U.Rows own s)).2.2=.inl () by rfl]
    change SlotRecipe2039.single (U.rowOwnerPos (.inl x))=
       SlotRecipe2039.single ((D.partitions own).rowEval (U.rowLocalCode (.inl x)))
    rw [U.rowLocalEval]
  · rcases p with ⟨⟨u,w⟩,ho,hg,hex⟩
    change D.owner u=own at ho
    subst own
    subst prev
    change D.dest (⟨u,w⟩ : D.Transfer)=g at hg
    subst g
    unfold OwnerPacketPartition2039.codeRecipe evalRecipe2039
    change D.recipe ⟨u,w⟩ = _
    unfold OwnerSystem2039.recipe transferRecipe2039
    rfl

/-- The exact enumerated receiver rows have private pivots and actual
mask compatibility uniformly, using only finite original placements. -/
theorem rowsCompatible [Fintype I] (c : ℕ) (own prev : Fin a) (hn : D.next own=prev) (s : Fin ell) :
    let rows := fun j:Fin (Fintype.card (U.Rows own s)) =>
      (D.rowData c (U.rowCode own prev hn s (U.rowEnum own s j))).2.1
    Function.Injective (fun j=>(rows j).pivot) ∧
      ∀j k,(rows j).compatible (rows k).pivot := by
  let code : Fin (Fintype.card (U.Rows own s))↪(D.partitions own).LocalCode :=
    (U.rowEnum own s).toEmbedding.trans ⟨U.rowLocalCode,U.rowLocalCodeInj⟩
  obtain ⟨inj,comp⟩ := (D.partitions own).codesPrivateCompatible
    (show b-D.M prev+D.d own=D.M own by rw [←hn];exact D.sizeEq own)
    code (fun i j h=>U.rowLocalOneEval _ _ h)
  dsimp only
  constructor
  · intro i j h
    apply inj
    exact (congrArg SlotRecipe2039.pivot (U.rowLocalRecipe c own prev hn s (U.rowEnum own s i))).symm.trans
      (h.trans (congrArg SlotRecipe2039.pivot (U.rowLocalRecipe c own prev hn s (U.rowEnum own s j))))
  · intro i j
    rw [U.rowLocalRecipe,U.rowLocalRecipe]
    exact comp i j

end
end PlacedReceiver
end OwnerSystem2039
#print axioms OwnerSystem2039.PlacedReceiver.rowsCompatible
end RectangularH3.FA2039S
