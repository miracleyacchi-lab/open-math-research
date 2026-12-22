import X2CotypeOwnerAssignment1444

namespace RectangularH3.X2
open Matrix

variable {K B T J A D U E H VN VO VV : Type} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H VN VO VV

/-- Literal original physical slots; target coefficients will be added by
the accepted admission map. No choice of chart labels is made here. -/
def x2CotypeLiteralSourceSlots1741
    (s d : F → K) (z : F → J → K) (anchor : K)
    (WB : Matrix B A K) (WP : Matrix A D K) (WC : Matrix A H K)
    (RO : Matrix F U K) (RR : Matrix F E K) : Slot → K
    | .slope i => s i
    | .speed i => d i
    | .third i j => z i j
    | .w i j => WB i j
    | .wp i j => WP i j
    | .wc i j => WC i j
    | .outRest i j => RO i j
    | .rest i j => RR i j
    | .anchor => anchor
    | _ => 0

theorem x2_cotype_literal_source_slots1741
    (s d : F → K) (z : F → J → K) (anchor : K)
    (WB : Matrix B A K) (WP : Matrix A D K) (WC : Matrix A H K)
    (RO : Matrix F U K) (RR : Matrix F E K)
    (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) :
    let t : Slot → K := x2CotypeLiteralSourceSlots1741 s d z anchor WB WP WC RO RR
    cotypeOwnerSource1444 t star e =
      (cotypeFullOutSource1444 (cotypeBasicLift1444 WB) WP
        (cotypeBasicCleared1419 (s ∘ Sum.inl) (s (.inr star))) RO RR).submatrix id e := by
  rfl

#print axioms x2_cotype_literal_source_slots1741
end RectangularH3.X2
