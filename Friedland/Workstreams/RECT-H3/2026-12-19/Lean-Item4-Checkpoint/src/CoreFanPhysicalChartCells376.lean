import CoreFanPhysicalCellCoords374
import CoreFanReserveSlots192

/-! The mixed chart coordinates index precisely the actual common
physical record. The complement block is the restored private graph;
the selected-second block is the independent scalar reserve record. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

variable {p s k B : ℕ}

def physicalFirst376 (mark : Fin k ↪ Fin p) : Fin k ↪ Fin p ⊕ Fin s :=
  mark.trans Function.Embedding.inl

def physicalSecond376 : Fin k ↪ Fin B ⊕ Fin k :=
  Function.Embedding.inr

def physicalChartCell376 (mark : Fin k ↪ Fin p) :
    ReserveNonmark192 mark s ⊕ (Fin k × Fin B) →
      PhysicalCell374 (physicalFirst376 (s:=s) mark) (physicalSecond376 (B:=B))
  | .inl (.inl (a,i)) =>
    ⟨(.inr a,.inr i), ⟨.inr ⟨i,rfl⟩, fun j hj => by
      have hh := (Prod.mk.inj hj).1
      change Sum.inl (mark j) = Sum.inr a at hh
      cases hh⟩⟩
  | .inl (.inr x) =>
    ⟨(.inl x.val.1,.inr x.val.2), ⟨.inr ⟨x.val.2,rfl⟩, fun j hj =>
      x.property ((Sum.inl.inj (Prod.mk.inj hj).1).symm.trans
        (congrArg mark (Sum.inr.inj (Prod.mk.inj hj).2)))⟩⟩
  | .inr (i,j) =>
    ⟨(.inl (mark i),.inl j), ⟨.inl ⟨i,rfl⟩, fun l hl => by
      have hh := (Prod.mk.inj hl).2
      change Sum.inr l = Sum.inl j at hh
      cases hh⟩⟩

def physicalChartCells376 (mark : Fin k ↪ Fin p) :
    (ReserveNonmark192 mark s ⊕ (Fin k × Fin B)) ≃
      PhysicalCell374 (physicalFirst376 (s:=s) mark) (physicalSecond376 (B:=B)) :=
  Equiv.ofBijective (physicalChartCell376 mark) <| by
    constructor
    · rintro ((⟨a,i⟩ | ⟨⟨a,i⟩,ha⟩) | ⟨i,j⟩)
        ((⟨a',i'⟩ | ⟨⟨a',i'⟩,ha'⟩) | ⟨i',j'⟩) h <;>
        have hh := congrArg Subtype.val h <;>
        simp [physicalChartCell376, Prod.mk.injEq] at hh ⊢ <;>
        exact hh
    · rintro ⟨⟨a,j⟩,hj,hne⟩
      rcases j with j | j
      · have hleft : a ∈ Set.range (physicalFirst376 (s:=s) mark) := by
          apply hj.resolve_right
          rintro ⟨i,hi⟩
          change Sum.inr i = Sum.inl j at hi
          cases hi
        obtain ⟨i,hi⟩ := hleft
        subst a
        exact ⟨.inr (i,j),Subtype.ext rfl⟩
      · rcases a with a | a
        · have ha : a ≠ mark j := fun h => hne j (by subst a; rfl)
          exact ⟨.inl (.inr ⟨(a,j),ha⟩),Subtype.ext rfl⟩
        · exact ⟨.inl (.inl (a,j)),Subtype.ext rfl⟩

/-- Pairing the physical record with its true scalar and private array
coordinates, not merely a finite set of the same cardinality. -/
def physicalMixedCellReadout376 (mark : Fin k ↪ Fin p) :
    physicalCellRecord323 (physicalFirst376 (s:=s) mark)
      (physicalSecond376 (B:=B)) ≃ₗ[ℂ]
      ((ReserveNonmark192 mark s ⊕ (Fin k × Fin B)) → ℂ) :=
  (physicalRecordCoords374 _ _).trans
    (LinearEquiv.funCongrLeft ℂ ℂ (physicalChartCells376 mark))

#print axioms physicalMixedCellReadout376
end
end RectangularH3.FortyEight.SmallWide
