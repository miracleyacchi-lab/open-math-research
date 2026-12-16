import PacketLowerBridge
import PacketDuoCycle

/-!
# Complete divisible lower box, including the five one-colour exclusions

Every extra key here uses t=3. Even the one-unit slack case (13,62,108)
is obtained from the symbolic row construction, not from a large matrix.
-/
namespace RectangularH3.Packet

variable {a b c : ℕ}

theorem duo_exclusions (hh : Atlas.hard a b c = true) :
    GridSpan a b c (expected a b c) := by
  simp only [Atlas.hard,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
  rcases hh with ⟨rfl,h⟩ | ⟨⟨rfl,rfl⟩,rfl⟩
  · rcases h with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩
    · apply Duo.grid (m:=34) (t:=3) (u:=9) (n:=22) (d:=11) (by decide) (by decide)
      constructor <;> decide +kernel
    · apply Duo.grid (m:=36) (t:=3) (u:=10) (n:=23) (d:=12) (by decide) (by decide)
      constructor <;> decide +kernel
    · apply Duo.grid (m:=37) (t:=3) (u:=10) (n:=24) (d:=12) (by decide) (by decide)
      constructor <;> decide +kernel
    · apply Duo.grid (m:=38) (t:=3) (u:=11) (n:=24) (d:=13) (by decide) (by decide)
      constructor <;> decide +kernel
  apply Duo.grid (m:=37) (t:=3) (u:=10) (n:=24) (d:=12) (by decide) (by decide)
  constructor <;> decide +kernel

theorem lower_divisible_complete (hs : Strict a b c) (ha : 13 ≤ a)
    (ha' : a ≤ 24) (hb : b ≤ 64) (hl : L a b + 5 ≤ c) (hu : c+6 ≤ 2*L a b)
    (hd : a ∣ expected a b c) :
    GridSpan a b c (expected a b c) := by
  cases hh : Atlas.hard a b c with
  | true => exact duo_exclusions hh
  | false => exact lower_divisible_except hs ha ha' hb hl hu hd hh

#print axioms duo_exclusions
#print axioms lower_divisible_complete

end RectangularH3.Packet
