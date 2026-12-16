import PacketAtlas13B13
import PacketAtlas13B33
import PacketAtlas13B44
import PacketAtlas13B55
import PacketShiftGate
import PacketDuoAtlas

/-!
# Arithmetic shard to genuine integer-grid rank

No candidate table is taken on trust. Each non-skipped key either uses
the symbolic divisible result or has a checked shifted certificate.
-/
namespace RectangularH3.Packet.Thirteen

variable {b c : ℕ}

theorem width_certified (hl : 13 ≤ b) (hu : b ≤ 64) :
    ∃ data, certified b (mask b) data := by
  by_cases h₁ : b ≤ 32
  · exact section13 b hl h₁
  by_cases h₂ : b ≤ 43
  · exact section33 b (by omega) h₂
  by_cases h₃ : b ≤ 54
  · exact section44 b (by omega) h₃
  exact section55 b (by omega) hu

theorem covered (hs : Strict 13 b c) (hb : b ≤ 64)
    (hl : L 13 b + 5 ≤ c) (hu : c+6 ≤ 2*L 13 b)
    (hm : skipped b (c-(b+16)) = false) :
    GridSpan 13 b c (expected 13 b c) := by
  obtain ⟨data,hd⟩ := width_certified hs.ordered₁ hb
  have ha : L 13 b = 13+b-2 := rfl
  have hh := apply_plan (b:=b) (c:=c) (by omega) (by omega) hd hm
  rcases hh with hd' | ⟨code,hcode⟩
  · apply lower_divisible_complete hs (by decide) (by decide) hb hl hu
    rw [expected,Nat.ceilDiv_eq_add_pred_div]; exact hd'
  exact Shift.gate hs.first (Nat.zero_lt_of_lt hs.ordered₂) hcode

theorem lower_iff_remaining :
    (∀ b c, Strict 13 b c → b ≤ 64 → L 13 b + 5 ≤ c → c+6 ≤ 2*L 13 b →
      GridSpan 13 b c (expected 13 b c)) ↔
    (∀ b c, Strict 13 b c → b ≤ 64 → L 13 b + 5 ≤ c → c+6 ≤ 2*L 13 b →
      skipped b (c-(b+16)) = true → GridSpan 13 b c (expected 13 b c)) := by
  constructor
  · exact fun h b c hs hb hl hu _ => h b c hs hb hl hu
  intro h b c hs hb hl hu
  cases he : skipped b (c-(b+16)) with
  | true => exact h b c hs hb hl hu he
  | false => exact covered hs hb hl hu he

#print axioms covered
#print axioms lower_iff_remaining

end RectangularH3.Packet.Thirteen
