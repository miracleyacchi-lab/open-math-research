import LayeredGate
import PencilGate
import MixedPencilSelect

namespace RectangularH3.Submission
open scoped Nat

theorem primary_implies_layered {a b c : ℕ}
    (h : Packet.HasPrimary a b c (expected a b c)) : Packet.HasLayerCover a b c := by
  obtain ⟨M,hm,hp⟩ := h
  refine ⟨M,fun _ => 1,hm,fun i => ?_⟩
  have hi := hp i
  unfold Packet.PrimaryCut at hi
  unfold Packet.LayerCut
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hi
  simp only [one_mul,mul_one]
  exact ⟨h₁,h₂,h₃,by omega,by omega,by omega,by decide,by omega,by omega,by omega,h₆⟩

theorem old_pencil_subsumed {a b c : ℕ} (hs : Strict a b c)
    (hx : L a b+1 < deficit a b c) (hh : Packing.HasPencilCover a b c) :
    Packing.MixedPencilCheck a b c := by
  let r := expected a b c
  let E := deficit a b c
  let d := E-L a b
  let k := E/d
  let w := c ⌈/⌉ (r-c)
  change 0<d ∧ d∣E ∧ a+2≤k ∧ k≠2*a-1 at hh
  obtain ⟨hd,hdv,hk,hne⟩ := hh
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hD : E=d*k := (Nat.mul_div_cancel' hdv).symm
  have hL : L a b=d*(k-1) := by
    rw [Nat.mul_sub,Nat.mul_one,← hD]
    change L a b+1<E at hx
    dsimp only [d]
    omega
  have hd2 : 2≤d := by
    change L a b+1<E at hx
    dsimp only [d]
    omega
  have hr := expected_pos_lt_product hs
  have hbudget : E*c ≤ r*L a b :=
    ((critical_plateau (by omega) hr.1 hr.2.le (by unfold L; omega)).mp rfl).2
  have hb' : d*(c*k) ≤ d*(r*(k-1)) := by
    rw [hD,hL] at hbudget
    calc
      d*(c*k) = (d*k)*c := by ac_rfl
      _ ≤ r*(d*(k-1)) := hbudget
      _ = d*(r*(k-1)) := by ac_rfl
  have hck : c*k ≤ r*(k-1) := Nat.le_of_mul_le_mul_left hb' hd
  have hck' : c*(k-1)+c ≤ r*(k-1) := by
    rwa [show c*(k-1)+c=c*k by rw [← Nat.mul_succ]; congr 1; omega]
  have hcr : c<r := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right (k-1) hn
    omega
  have hw : w≤k-1 := (ceilDiv_le_iff_le_mul (by omega : 0<r-c)).2 (by
    rw [Nat.sub_mul]
    omega)
  let u := k+1-a
  have hu : 3≤u := by dsimp [u]; omega
  have hun : u≠a := by dsimp [u]; omega
  have hqu : k-1≤a+u-2 := by dsimp [u]; omega
  have hbu : b = u+(d-1)*(k-1) := by
    have he : d*(k-1)=(d-1)*(k-1)+(k-1) := by
      conv_lhs => rw [show d=d-1+1 by omega]
      rw [Nat.add_mul,Nat.one_mul]
    rw [he] at hL
    unfold L at hL
    dsimp [u]
    omega
  apply Packing.mixedPencilCheck_iff.mpr
  change 2≤d ∧ c<r ∧ ∃ u, 3≤u ∧ u≠a ∧ w≤a+u-2 ∧ u+(d-1)*w≤b
  exact ⟨hd2,hcr,u,hu,hun,hw.trans hqu,
    by rw [hbu]; exact Nat.add_le_add_left (Nat.mul_le_mul_left (d-1) hw) u⟩

#print axioms primary_implies_layered
#print axioms old_pencil_subsumed
end RectangularH3.Submission
