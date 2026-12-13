import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ResearchVerification.Friedland.RectH2.GapBound

set_option maxHeartbeats 1400000 in
theorem depth_parity (s d x y k J D r : ℕ) (hs : 2*d+4 ≤ s)
    (h₀ : k+J=3*s) (hD : y+D=J)
    (h₁ : r=3*x+(3*d+2)*k) (h₂ : r=3*y+(3*d+1)*J)
    (hx : 3*d+2 ≤ x) (hfit : x*J ≤ k*y+r) (hbad : r < x*D) :
    4*d+5 ≤ s ∧ (s%2=0 → 6*d+6 ≤ s) := by
  by_contra hn
  have h₃ : s ≤ 6*d+4 := by omega
  by_cases h : J≤k+4
  · have he : x+D+(d+1)*k=s+(d+1)*J := by
      nlinarith only [h₀,hD,h₁,h₂]
    have hxs : x+D ≤ s+4*d+4 := by
      nlinarith only [he,Nat.mul_le_mul_left (d+1) h]
    have hi : 2*k+4 ≥ 3*s := by omega
    have hq : (s+4*d+1)^2 ≤ 4*(3*d+2)*k := by
      have e₂ : s+1 ≤ 8*d+8 := by omega
      have hp := Nat.mul_le_mul_left (2*(3*d+2)) hi
      have hd := Nat.mul_le_mul_left (s-(2*d+2)) e₂
      have hf : (2*d+2)+(s-(2*d+2))=s := by omega
      have hg : 1 ≤ s-(2*d+2) := by omega
      nlinarith only [hp,hd,hg,
        congrArg (fun z => z*(s+1)) hf,congrArg (fun z => z*(8*d+8)) hf]
    have hsum : 3 ≤ D := by
      by_contra! h'
      have hh := Nat.mul_le_mul_left x (show D ≤ 3 by omega)
      nlinarith only [hh,h₁,hbad,Nat.zero_le ((3*d+2)*k)]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hsum
    have hxu : x+u ≤ s+4*d+1 := by omega
    have hxy := Nat.mul_le_mul hxu hxu
    have hsq : 4*x*u ≤ (x+u)^2 := by
      rcases le_total x u with hl|hl
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
        nlinarith only [Nat.zero_le (t^2)]
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
        nlinarith only [Nat.zero_le (t^2)]
    rw [hu] at hbad
    nlinarith only [hxy,hsq,hq,hbad,h₁]
  · have hid : 3*x+(3*d+2)*k=3*y+(3*d+1)*J := by omega
    have hw : (3*d+1)*k*J + 3*x*J ≤
        (3*d+2)*k*k+3*k*x+9*x+3*(3*d+2)*k := by
      have e := congrArg (fun z => k*z) hid
      nlinarith only [e,hfit,h₁]
    by_cases he : J=k+5
    · have hk : k≤6*d+2 := by omega
      rw [he] at hw
      nlinarith only [hw,hx,Nat.mul_le_mul_left k hk,hk]
    · have hj : k+6≤J := by omega
      have hk : k ≤ 9*d+3 := by omega
      have hw' := Nat.mul_le_mul_left ((3*d+1)*k+3*x) hj
      nlinarith only [hw,hw',hx,Nat.mul_le_mul_left k hk,hk]

end ResearchVerification.Friedland.RectH2.GapBound
