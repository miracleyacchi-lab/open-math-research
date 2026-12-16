import SeamDigits52

/-! Integral exits are kept separate. Every other digit fits a
single fixed relay in the first residue or one of two explicit exits
in the second residue. All variables, including the signed offset,
remain symbolic. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
variable {b c m K D l u : ℕ} {j p r : ℤ}

set_option maxHeartbeats 700000 in
theorem first_room (P : Gear b c m 1 K D l u j p r) (hz : j≠0)
    (hi : j=8 → c+4≠2*b) :
    Terms b c m K D l K D m l 3 1 := by
  obtain ⟨hb,hm,hc,he,hD,hd,hp,hk,hx,hn,hl,hr,hu,h₀,h₁⟩ := P
  have hf : 2*(u:ℤ)≤6*D+10 ∧ 2*(u:ℤ)≤6*D+2*p ∧ 2*(u:ℤ)≤6*D+p+14+r := by
    rcases le_or_gt r 2 with h|h
    · have hk' := mul_le_mul_of_nonneg_left h (show 0≤(K:ℤ) by omega)
      have ha : 10*p≤p*p+25 := by nlinarith only [sq_nonneg (p-5)]
      have hB : 8*p≤p*p+16 := by nlinarith only [sq_nonneg (p-4)]
      have hC : 9*p≤p*p+21 := by nlinarith only [sq_nonneg (2*p-9)]
      omega
    have heq : r=3 := by omega
    rw [heq] at h₀
    have hnp : p≠9 := by intro h; exact hi (by omega) (by omega)
    have hr' : p≤0 ∨ 10≤p := by
      by_contra! H
      have hv := mul_nonneg (show 0≤p-2 by omega) (show 0≤8-p by omega)
      have ha : 10*p≤p*p+9 := by omega
      nlinarith only [ha,hv]
    have ha : 10*p≤p*p ∧ 11*p≤p*p+10 ∧ 9*p≤p*p := by
      rcases hr' with a|a
      · have hh := mul_self_nonneg p
        omega
      have hh := mul_nonneg (show 0≤p-10 by omega) (show 0≤p-1 by omega)
      refine ⟨?_,?_,?_⟩ <;> nlinarith only [hh,a]
    omega
  exact one (by omega) (by omega) hb hm hc (by omega) (by omega) he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 700000 in
theorem other_room (P : Gear b c m 2 K D l u j p r) (hz : j≠0)
    (hi : j=8 → c+4≠2*b) :
    (u≤K+l+1 ∧ u≤m+D+5 ∧ b<m ∧ m<2*b ∧ m+2≤c ∧ c≤2*m+1) ∨
    Terms b c m K D l (K-1) (D+1) (m+1) (l-1) 2 3 := by
  obtain ⟨hb,hm,hc,he,hD,hd,hp,hk,hx,hn,hl,hr,hu,h₀,h₁⟩ := P
  have hf : K+l≤5*D+6 ∧ 2*(u:ℤ)≤12*D+p+22 ∧
      2*(u:ℤ)≤12*D+2*p+12 ∧ 2*(u:ℤ)≤12*D+3*p+14+r := by
    rcases le_or_gt r 5 with h|h
    · have hk' := mul_le_mul_of_nonneg_left h (show 0≤(K:ℤ) by omega)
      have ha : 12*p≤p*p+36 := by nlinarith only [sq_nonneg (p-6)]
      have hB : 44*p≤4*(p*p)+121 := by nlinarith only [sq_nonneg (2*p-11)]
      have hC : 10*p≤p*p+25 := by nlinarith only [sq_nonneg (p-5)]
      have hE : 9≤D ∨ p*p=9 := by
        rcases hd with a|a
        · exact .inl a
        right
        rw [show p=3 by omega];norm_num
      omega
    have heq : r=6 := by omega
    rw [heq] at h₀
    have hnp : p≠10 := by intro h; exact hi (by omega) (by omega)
    have hr' : p≤1 ∨ 11≤p := by
      by_contra! H
      have hv := mul_nonneg (show 0≤p-3 by omega) (show 0≤9-p by omega)
      have ha : 12*p≤p*p+20 := by omega
      nlinarith only [ha,hv]
    have ha : 13*p≤p*p+22 ∧ 12*p≤p*p+12 ∧ 11*p≤p*p+10 := by
      rcases hr' with a|a
      · have hh := mul_nonneg (show 0≤1-p by omega) (show 0≤10-p by omega)
        refine ⟨?_,?_,?_⟩ <;> nlinarith only [hh,a]
      have hh := mul_nonneg (show 0≤p-11 by omega) (show 0≤p-2 by omega)
      refine ⟨?_,?_,?_⟩ <;> nlinarith only [hh,a]
    omega
  by_cases ho : u≤K+l+1 ∧ u≤m+D+5
  · exact .inl (by omega)
  exact .inr (two (by omega) (by omega) hb hm hc (by omega) (by omega) he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

#print axioms first_room
#print axioms other_room
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
