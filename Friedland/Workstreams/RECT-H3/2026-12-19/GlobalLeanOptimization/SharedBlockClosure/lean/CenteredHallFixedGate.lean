import CenteredHallFixedLayout

open scoped BigOperators
namespace RectangularH3.Centered
open FloorRoster

def hallShiftedDemand {a : ℕ} (ha : 0<a) (r b c : ℕ) (i : Fin a) : ℕ :=
  hallLiteralDemand ha r b c (hallOwner ha i 2)

/-- Translates the paper's four local gates to the exact consecutive owner
blocks of the existing library. Checking every candidate visitor against
the same room is equivalent to checking the maximum visiting degree. -/
def hallFixedLocal {a : ℕ} (ha : 0<a) (r b c w : ℕ) : Prop :=
  let M := size (a:=a) r
  let K := hallOwnerWidth (a:=a) r b
  let d := hallOwnerDegree ha r b
  let e := hallReceiverHeight ha r c
  let Z := hallLiteralDemand ha r b c
  let s := hallLiteralSupply (a:=a) ha r b
  1≤w ∧ w+2<a ∧
  rosterHallTotal ha (hallRawDemand ha r b c)≤rosterHallTotal ha s ∧
  (∀ g : Fin a, 0<M g ∧ M g<b ∧ b<M g+M (hallOwner ha g 1) ∧
    M g+M (hallOwner ha g (-1))<c ∧
    M g+M (hallOwner ha g (-1))≤r ∧ w*(d g+2)≤M g) ∧
  (∀ (i g : Fin a), K g≤M i ∧
    M i≤e g*((M i-w)/(d i+1))) ∧
  (∀ (g : Fin a) (i : Fin (w+1)),
      (∑ j ∈ Finset.range (w+1), M (hallOwner ha g (-2-(j:ℤ))))+
        Z g+(e g-1)*d (hallOwner ha g (-2-(i.val:ℤ)))≤K g*e g)

theorem hallFixedSlots {a : ℕ} (ha : 0<a) (r b c w : ℕ) (k : ℤ)
    (heq : rosterHallTotal ha (hallShiftedDemand ha r b c) =
      rosterHallTotal ha (hallLiteralSupply ha r b))
    (ok : hallRosterShiftCheck ha (hallLiteralSupply ha r b) (hallShiftedDemand ha r b c) w k=true) :
    let s := hallLiteralSupply ha r b
    let d := hallShiftedDemand ha r b c
    let Q := rosterHallTotal ha s
    let edge := finiteHallEdge a ha (rosterHallPrefix ha s) (rosterHallPrefix ha d) Q k
    ∀ (j : Fin a) (i : ℤ), Nonempty (Fin (s j) ≃
      (Σ t : Fin (w+1), Fin (edge j t.val).toNat)) ∧
      Nonempty (Fin (hallLiteralDemand ha r b c (hallOwner ha (hallResidue a ha (i+w)) 2)) ≃
        (Σ t : Fin (w+1), Fin (edge (hallResidue a ha (i+t.val)) (w-t.val)).toNat)) :=
  hall_roster_slots_of_shift_check ha _ _ heq w k ok

/-- Each sender slot carries a genuine consecutive owner mark and a
direction index; transport is formed on precisely this product. -/
theorem hallSenderProductSlots {a : ℕ} (ha : 0<a) (r b : ℕ)
    (j : Fin a) {T : Type} (he : Nonempty (Fin (hallLiteralSupply ha r b j) ≃ T)) :
    Nonempty ((Fin (size r j) × Fin (hallOwnerDegree ha r b j)) ≃ T) := by
  obtain ⟨e⟩ := he
  exact ⟨finProdFinEquiv.trans e⟩

#print axioms hallSenderProductSlots
#print axioms hallFixedSlots
end RectangularH3.Centered
