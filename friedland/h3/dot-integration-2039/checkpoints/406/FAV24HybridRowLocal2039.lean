import FAV24HybridRowRecipesV22039

namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r}

namespace OwnerSystem2039
variable (D : OwnerSystem2039 a b r)
/-- Read the genuine owner-position coordinate through its original
partition equivalence. -/
theorem localEvalPos (u : Fin r) :
    (D.partitions (D.owner u)).mark (D.groupPos u).1 (D.localPos u)=D.ownerPos u := by
  change (D.partitions (D.owner u)).coords ((D.partitions (D.owner u)).coords.symm (D.ownerPos u))=D.ownerPos u
  exact Equiv.apply_symm_apply _ _

def evalSlot (u : Fin r) (j : Unit⊕Fin (D.d (D.owner u))) :=
  evalRecipe2039 (D.ownerPos u) (D.sourceEquiv u)
    (fun w=>D.transferKind (⟨u,w⟩ : D.Transfer))
    ((D.partitions (D.owner u)).mask (D.groupPos u).1 (D.localPos u)) j

theorem evalSlotCompat (u : Fin r) (x y : Unit⊕Fin (D.d (D.owner u))) :
    (D.evalSlot u x).compatible (D.evalSlot u y).pivot := by
  unfold evalSlot
  rw [←D.localEvalPos u]
  exact (D.partitions (D.owner u)).evalRecipeTrueCompatibility (D.sizeEq (D.owner u))
    (D.groupPos u).1 (D.localPos u) x y
end OwnerSystem2039

namespace SpecialClassData2039
variable (C : SpecialClassData2039 D H)

/-- Same true normal eval, ordinary radial vs genuine cofactor. -/
theorem normalOrdinaryCompat (p : C.rates.Normal) (u : Fin r) (own prev g : Fin a)
    (ho:D.owner p.val.1=own) (hu:D.owner u=own) (hn:D.next own=prev) (hg:D.dest p.val=g)
    (eq:p.val.1=u) : (C.normalRow (c:=c) p own prev g ho hn hg).1.compatible
      (C.ordinaryRow (c:=c) u own prev g hu).1.pivot := by
  subst u own prev
  change (D.evalSlot p.val.1 (.inr p.val.2)).compatible (D.evalSlot p.val.1 (.inl ())).pivot
  exact D.evalSlotCompat _ _ _

/-- Two true normal cofactor rows at one eval share exactly the same
original selected/complementary recipe. This is the already proved
private-pivot compatibility, not a comparison of independent kernels. -/
theorem normalNormalCompat (p q : C.rates.Normal) (own prev g : Fin a)
    (hp:D.owner p.val.1=own) (hq:D.owner q.val.1=own) (hn:D.next own=prev)
    (gp:D.dest p.val=g) (gq:D.dest q.val=g) (eq:p.val.1=q.val.1) :
    (C.normalRow (c:=c) p own prev g hp hn gp).1.compatible
      (C.normalRow (c:=c) q own prev g hq hn gq).1.pivot := by
  rcases p with ⟨⟨u,i⟩,hpu⟩
  rcases q with ⟨⟨v,j⟩,hqv⟩
  change u=v at eq
  subst v
  change D.owner u=own at hp hq
  subst own prev
  change (D.evalSlot u (.inr i)).compatible (D.evalSlot u (.inr j)).pivot
  exact D.evalSlotCompat _ _ _

/-- Any true normal kernel mask is confined to its original same normal
packet. Its complementary W coefficients are NOT assumed to be so. -/
theorem normalKernelGroup (p : C.rates.Normal) (own prev g : Fin a)
    (ho:D.owner p.val.1=own) (hn:D.next own=prev) (hg:D.dest p.val=g)
    (e:Fin (b-D.M prev)⊕Fin (D.d own)≃Fin (D.M own)) j mask
    (eq:(C.normalRow (c:=c) p own prev g ho hn hg).1=.kernel e j mask)
    (v:Fin (D.M own)) (hm:mask v=true) : C.group (D.mark own v)=C.group p.val.1 := by
  subst own prev
  have hwithin := (D.partitions (D.owner p.val.1)).evalRecipeWithin (D.sizeEq (D.owner p.val.1))
    (D.groupPos p.val.1).1 (D.localPos p.val.1) (.inr p.val.2)
  change RecipeWithin2039 ((D.partitions (D.owner p.val.1)).packetSet (D.groupPos p.val.1).1)
    (D.recipe p.val) at hwithin
  change D.recipe p.val=.kernel e j mask at eq
  rw [eq] at hwithin
  obtain ⟨w,hw⟩ := hwithin.2.2 v hm
  have eold : D.group (D.mark (D.owner p.val.1) v)=D.group p.val.1 := by
    rw [←hw]
    change D.group (D.groupMark (D.owner p.val.1) (D.groupPos p.val.1).1 w)=D.group p.val.1
    rw [D.group_mark]
    rfl
  exact (C.normalGroup _ _ p.2 eold).2

#print axioms OwnerSystem2039.evalSlotCompat
#print axioms normalOrdinaryCompat
#print axioms normalNormalCompat
#print axioms normalKernelGroup
end SpecialClassData2039
end
end RectangularH3.FA2039S
