import G29OneTargetAllocationData

namespace RectangularH3.G29OneTarget

def offset (i : Nat) : Nat := (r/25)*i+i*(r%25)/25

private theorem fits (i : Fin 25) : offset i.val+M i.val≤608 := by
  have h : ∀ t : Fin 25, offset t.val+M t.val≤608 := by decide +kernel
  exact h i

/-- The paper's actual original row-major ordering of its 608 marks, not
the older G29 bank roster or an arbitrary reindexing. -/
def nativeLabel (i : Fin 25) (j : Fin (M i.val)) : Fin 608 :=
  ⟨offset i.val+j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (fits i)⟩

theorem native_label_injective (i : Fin 25) : Function.Injective (nativeLabel i) := by
  intro a b h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

theorem native_labels_complete :
    (List.range 25).flatMap (fun i => List.range' (offset i) (M i)) =
      List.range 608 := by decide +kernel

theorem native_labels_disjoint (i k : Fin 25) (h : i.val<k.val)
    (j : Fin (M i.val)) (l : Fin (M k.val)) :
    (nativeLabel i j).val < (nativeLabel k l).val := by
  have hm : ∀ a b : Fin 25, a.val<b.val → offset a.val+M a.val≤offset b.val := by
    decide +kernel
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (Nat.le_trans (hm i k h) (Nat.le_add_right _ _))

#print axioms native_label_injective
#print axioms native_labels_complete
#print axioms native_labels_disjoint
end RectangularH3.G29OneTarget
