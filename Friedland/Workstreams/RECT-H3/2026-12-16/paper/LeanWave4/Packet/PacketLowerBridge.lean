import PacketLayered
import PacketLowerAtlas

/-!
# From kernel-checked arithmetic to genuine lower-band grid witnesses

The five explicit hard keys are exclusions of this proof only.
The atlas is independent of the geometry; no rank oracle is used.
-/
namespace RectangularH3.Packet

variable {a b c : ℕ}

theorem lower_divisible_except (hs : Strict a b c) (ha : 13 ≤ a)
    (ha' : a ≤ 24) (hb : b ≤ 64) (hl : L a b + 5 ≤ c) (hu : c+6 ≤ 2*L a b)
    (hd : a ∣ expected a b c) (hh : Atlas.hard a b c = false) :
    GridSpan a b c (expected a b c) := by
  have hk := Atlas.keys_of_row (Atlas.through24 ha ha') hs.ordered₁ hb hl hu
  let r := expected a b c
  let m := r/a
  let q := Atlas.qAt c m
  have hmod : Atlas.rank a b c % a = 0 := by
    unfold Atlas.rank
    simpa only [expected,Nat.ceilDiv_eq_add_pred_div] using Nat.mod_eq_zero_of_dvd hd
  have he : Atlas.cut b c r m q = true := by
    simp only [Atlas.key,hmod,beq_self_eq_true,if_true,hh,Bool.false_or] at hk
    exact hk
  simp only [Atlas.cut,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at he
  have hsum : ∑ _i : Fin a, m = expected a b c := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_div_cancel' hd
  have hc := hs.ordered₂
  apply layered_primary (fun _ : Fin a => m) (fun _ => q) (by omega) hsum (by omega)
  intro _
  exact ⟨he.1,he.2.1,he.1,he.2.2⟩

#print axioms lower_divisible_except

end RectangularH3.Packet
