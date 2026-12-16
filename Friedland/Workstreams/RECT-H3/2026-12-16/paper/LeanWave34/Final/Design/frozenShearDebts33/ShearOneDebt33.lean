import ShearDebt32
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

/-- Settle a remaining two-cell row debt at its individually rounded cost. -/
theorem settle_one (a i : Fin s) (v : Bool ↪ Owner s d) (hne : ∀ b, Sum.inl i≠v b) :
    Pack 1 (fun S : Lab s d f => Owned a S → DebtPaid S i v) := by
  refine Pack.one (e (.inl i)) (two (y (v false)) (y (v true))) ?_
  intro S prod H
  have step (w) : cell (.inl i) (y (v false)) w + cell (.inl i) (y (v true)) w ∈ S := by
    convert prod w using 1
    funext z
    simp only [cell,ten,two,Pi.add_apply]
    ring
  have p := triple S (hne false) (hne true) (v.injective.ne Bool.false_ne_true)
    (H.oldRow _ _) (H.right _ _) ((S.add_mem_iff_left (H.right _ (v true))).mp (step _))
  rintro (_|_) w
  · exact p w
  · exact (S.add_mem_iff_right (p w)).mp (step w)

#print axioms settle_one
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
