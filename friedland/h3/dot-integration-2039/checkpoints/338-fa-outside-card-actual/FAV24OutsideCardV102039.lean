import FAV24ReceiverPackingDataV102039

namespace RectangularH3.FA2039S
namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

/-- Count exactly the exterior marks of the two fixed actual owner
classes. This identity applies also when there are more exterior labels
than paid seats; no native truncation is used for signed cases. -/
theorem outsideCard {g : Fin a} {t : ℕ} (seq : Fin (t+1)≃{i:Fin a//i≠g}) :
    Fintype.card (D.OutsideMark g (seq 0).val)=r-D.M g-D.M (seq 0).val := by
  classical
  let fixed := fixedReceiverMarks2039 (fun i=>D.M (seq i).val) (D.receiverLabels g seq)
  have fixedOwners (u : Fin r) : u∈Set.range fixed ↔ D.owner u=g ∨ D.owner u=(seq 0).val := by
    constructor
    · rintro ⟨j,rfl⟩
      change D.owner (Sum.elim (fun v=>D.mark g v)
        (fun v=>D.mark (seq 0).val v) (finSumFinEquiv.symm j))=g ∨
         D.owner (Sum.elim (fun v=>D.mark g v)
        (fun v=>D.mark (seq 0).val v) (finSumFinEquiv.symm j))=(seq 0).val
      cases he : finSumFinEquiv.symm j with
      | inl v => exact Or.inl (D.owner_mark g v)
      | inr v => exact Or.inr (D.owner_mark _ v)
    · intro h
      have markTransport {i:Fin a} (e:D.owner u=i) :
          D.mark i (Fin.cast (congrArg D.M e) (D.ownerPos u))=u := by
        subst i
        exact D.labels.apply_symm_apply u
      rcases h with h|h
      · let j : Fin (D.M g) := Fin.cast (congrArg D.M h) (D.ownerPos u)
        refine ⟨finSumFinEquiv (.inl j),?_⟩
        change Sum.elim (fun v=>D.mark g v) (fun v=>D.mark (seq 0).val v)
          (finSumFinEquiv.symm (finSumFinEquiv (.inl j)))=u
        rw [Equiv.symm_apply_apply]
        exact markTransport h
      · let j : Fin (D.M (seq 0).val) := Fin.cast (congrArg D.M h) (D.ownerPos u)
        refine ⟨finSumFinEquiv (.inr j),?_⟩
        change Sum.elim (fun v=>D.mark g v) (fun v=>D.mark (seq 0).val v)
          (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))=u
        rw [Equiv.symm_apply_apply]
        exact markTransport h
  let eq : D.OutsideMark g (seq 0).val≃{u:Fin r//u∉Set.range fixed} :=
    ⟨fun u=>⟨u.val,fun h=>((fixedOwners u.val).mp h).elim u.2.1 u.2.2⟩,
     fun u=>⟨u.val,fun h=>u.2 ((fixedOwners u.val).mpr (.inl h)),
       fun h=>u.2 ((fixedOwners u.val).mpr (.inr h))⟩,
     fun _=>rfl,fun _=>rfl⟩
  rw [Fintype.card_congr eq,Fintype.card_subtype_compl (fun u:Fin r=>u∈Set.range fixed),
    Fintype.card_range]
  simp only [Fintype.card_fin]
  omega

end
end OwnerSystem2039
#print axioms OwnerSystem2039.outsideCard
end RectangularH3.FA2039S
