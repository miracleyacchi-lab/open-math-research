import OuterNearCollisionAssembly

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section

variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable {M b : ℕ}

abbrev NearSites (I W : Type) := CollisionIndex I W ⊕ W

omit [DecidableEq I] [DecidableEq W] in
/-- The checked collision budget supplies genuinely distinct evaluations,
private support labels and anchors in one source. -/
theorem near_sites_from_budget
    (h : (Fintype.card W+1)*Fintype.card I+Fintype.card W ≤ M) :
    Nonempty (NearSites I W ↪ Fin M) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [NearSites,CollisionIndex,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_comm] using h

def literalSites (e : NearSites I W ↪ Fin M) : CollisionSites I W M :=
  ⟨fun i => e (.inl (.inl i)),fun w i => e (.inl (.inr (w,i))),fun w => e (.inr w)⟩

/-- The selected middle tests are coordinate probes of the same source
frame, and anchors are invisible in those coordinates. -/
def literalProbe (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b) :
    Coords b →ₗ[ℂ] (CollisionIndex I W → ℂ) where
  toFun y p := y (B (e (.inl p)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [Fintype W] in
theorem literal_probe_selected (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (i : CollisionIndex I W) :
    literalProbe e B (axis (B (e (.inl i))))=collisionAxis i := by
  funext j
  simp [literalProbe,axis,collisionAxis,B.injective.eq_iff,e.injective.eq_iff]

omit [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W] in
theorem literal_probe_anchor (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (w : W) :
    literalProbe e B (axis (B (e (.inr w))))=0 := by
  funext j
  simp [literalProbe,axis,B.injective.eq_iff,e.injective.eq_iff]

/-- The actual +1 owner vector used by the band, in the same source coordinates. -/
def standingBand (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (w : W) : Coords b :=
  ∑ i, axis (B (e (.inl (.inr (w,i))))) -
    (Fintype.card I : ℂ) • axis (B (e (.inr w)))

omit [Fintype W] [DecidableEq I] [DecidableEq W] in
theorem literal_band_charge (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (w : W) :
    (∑ j, collisionWeight (literalSites e) w j • axis (B j)) + (-standingBand e B w)=0 := by
  rw [collision_weight_sum]
  exact add_neg_cancel _

#print axioms near_sites_from_budget
#print axioms literal_probe_selected
#print axioms literal_probe_anchor
#print axioms literal_band_charge
end
end RectangularH3.PaperOuter44.Receiver
