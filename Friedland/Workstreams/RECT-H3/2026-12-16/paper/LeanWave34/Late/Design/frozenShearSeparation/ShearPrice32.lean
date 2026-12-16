import ShearBreak32
import OddTailGate21
import SteinerLegacy26
import MixedOptimal27

/-! Exclude the old gate union at exact critical cost. Even if the
owner count of each pair is exactly affordable, the last singleton
would have to carry at least p(p−1) more actual cross terms. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem no_odd_exact {a b c r p : ℕ} (hp : 2≤p) (h0 : 0<L a b)
    (he : a*b=r+p*L a b) (hr : r=p*c) : ¬Wide.OddGate a b c r := by
  rintro ⟨ho,h⟩
  obtain ⟨_,hab,t,s,_,_,hs,hpair,hm,htail⟩ := Wide.odd_budget_optimal.mp h
  have ht : 2*p≤t := by
    apply Nat.le_of_mul_le_mul_right _ h0
    rw [Nat.mul_assoc]
    omega
  have hcap : c/2*(2*p)+p=r := by
    rw [hr]
    calc
      _ = p*(2*(c/2)+1) := by ring
      _ = _ := by rw [show 2*(c/2)+1=c by omega]
  have hv := Nat.mul_le_mul_left (c/2) ht
  have hs0 : s≤p := by omega
  have hbal : (a-s)*(b-s)+s+s*L a b+s=a*b+s*s := by
    have x : (a-s)+s=a := Nat.sub_add_cancel hs
    have y : (b-s)+s=b := Nat.sub_add_cancel (hs.trans hab)
    have hl : L a b+2=a+b := by unfold L at *;omega
    calc
      _ = (a-s)*(b-s)+s*(L a b+2) := by ring
      _ = _ := by
        rw [hl]
        generalize a-s=u at *
        generalize b-s=v at *
        rw [←x,←y]
        ring
  have bound : s*L a b+s<p*L a b+s*s := by
    rcases eq_or_lt_of_le hs0 with h|h
    · have h2 := Nat.mul_le_mul_left s (show 2≤s by omega)
      rw [h] at *
      omega
    have h1 := Nat.mul_lt_mul_of_pos_right h h0
    by_cases h2 : s=0
    · omega
    have h3 := Nat.mul_le_mul_left s (show 1≤s by omega)
    omega
  omega

theorem no_old_three {a b c r : ℕ} (h : 3*r+a*L a b<3*(a*b)) :
    ¬AllSteinerGate a b c r ∧ ¬MixedOptimalGate a b c r := by
  constructor
  · intro x
    obtain ⟨q,_,ha,_,_,hc⟩ := all_steiner_gate_iff.mp x
    exact (not_le_of_gt h) (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _))
  · rintro ⟨_,hl,H⟩
    obtain ⟨_,_,_,q,_,_,_,_,ha,_,_,hc⟩ := (optimized_mix_budget_iff hl).mp H
    have := Nat.mul_le_mul_right (L a b) ha
    rw [Nat.mul_sub_left_distrib] at hc
    omega

theorem no_old_two {a b c r : ℕ} (h : 2*r+a*L a b<2*(a*b)) :
    ¬Wide.Gate a b c r ∧ ¬Wide.OddGate a b c r := by
  constructor
  · intro x
    obtain ⟨_,_,_,_,_,ha,_,hc⟩ := Wide.gate_iff.mp x
    exact (not_le_of_gt h) (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _))
  · rintro ⟨_,H⟩
    obtain ⟨_,_,_,_,_,ha,_,hc,_,_⟩ := Wide.odd_budget_optimal.mp H
    exact (not_le_of_gt h) (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _))

theorem perfect_plateau {a b c t p : ℕ} (hp : 0<p) (h0 : 0<L a b)
    (he : a*b=p*(L a b+c)) (hr : expected a b c=p*c)
    (ht : c≤t) (hf : expected a b c=expected a b t) : t=c := by
  have hx : a+b+t-2=L a b+t := by unfold L at *;omega
  have hm : a*b*t≤(L a b+t)*expected a b c := by
    rw [hf,←hx]
    exact (ceilDiv_le_iff_le_mul (show 0<a+b+t-2 by omega)).mp le_rfl
  have hy : p*L a b*t+p*c*t≤p*L a b*c+p*c*t := by
    calc
      _ = a*b*t := by rw [he];ring
      _ ≤ _ := hm
      _ = _ := by rw [hr];ring
  exact le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hy)
    (Nat.mul_pos hp h0)) ht

#print axioms no_odd_exact
#print axioms no_old_three
#print axioms no_old_two
#print axioms perfect_plateau
end RectangularH3.ShortPencil.Steiner.Directed.Shear
