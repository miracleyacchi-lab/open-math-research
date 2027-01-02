import U2RelaySolve
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate RectangularH3.DuetU2 Finset Compact
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7900000
set_option maxRecDepth 28000
variable {a b c r : ℕ} (u : Relay.Plan a) (g : Fin a)

/-- In the adjacent pair, only the left positions of the first block need
    to be withheld. In particular the second block is unrestricted. -/
theorem adjacent (wide : ∀i, b+u.h i ≤ u.M i+u.M (next59 i)) (x : u.Point) :
    ∃ m : Model u.links b, full187 u.blk next59 x m.D := by
  let S := univ.image (u.L (u.blk x))
  let Z := zone u.blk next59 x
  have ct : Z.card = u.M (u.blk x) + u.M (next59 (u.blk x)) := by
    rw [←u.adj]
    simp [Z,zone,Fintype.card_subtype]
  have sub : S⊆Z := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_univ _,.inl rfl⟩
  have ht : S.card≤u.h (u.blk x) := card_image_le.trans (by simp)
  have sz : b≤(Z \ S).card := by
    have := card_sdiff_add_card_eq_card sub
    have := wide (u.blk x)
    omega
  let f : Fin b → u.Point := fun j => (Z \ S).equivFin.symm (Fin.castLE sz j)
  have inj : Function.Injective f := fun j k eq =>
    Fin.castLE_injective sz ((Z \ S).equivFin.symm.injective (Subtype.ext eq))
  have loc (j : Fin b) : f j∈Z ∧ f j∉S :=
    mem_sdiff.mp ((Z \ S).equivFin.symm (Fin.castLE sz j)).property
  apply prescribe x _ _ (u.fits (u.blk x)) (u.right (u.blk x)) f inj (fun j => (loc j).1)
  intro j h
  exact u.vanish (u.blk x) (Pi.single h 1) (f j) (mem_filter.mp (loc j).1).2 (loc j).2

theorem away (i : u.Point) (hi : u.blk i=g) (h : u.Link) :
    u.inverse (prev59 g) i h = 0 := by
  have eq : u.blk i=next59 (prev59 g) := hi.trans (cycle59 (by have := u.lo;omega) g).2.1.symm
  rcases i with ⟨k,j⟩
  change k=next59 (prev59 g) at eq
  subst k
  exact u.vanishNext (prev59 g) (Pi.single h 1) j

#print axioms adjacent
#print axioms away
end
end RectangularH3.U2Jan.Relay.Plan
