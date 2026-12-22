import SmallDeficitSaturation0258

namespace RectangularH3.Backwards107

theorem five_first_rank_strict_jump0258 {b : Nat} (hb : 5≤b) :
    expected 5 b (b+1)<expected 5 b (b+2) := by
  by_cases h7 : 7≤b
  · have hs1 : Strict 5 b (b+1) := ⟨by decide,hb,by omega,by unfold Upper; omega⟩
    have hs2 : Strict 5 b (b+2) := ⟨by decide,hb,by omega,by unfold Upper; omega⟩
    let D := 2*b+4
    let M := 5*b*(b+3)
    let q := M/(D+1)
    have hD0 : 0<D := by dsimp [D]; omega
    have hD : 0<D+1 := by omega
    have hProd : D*(D+1)≤M := by
      have h0 : 28≤b*(b-3) := Nat.mul_le_mul h7 (by omega : 4≤b-3)
      have h1 : b*(b-3)+3*b=b*b := by
        rw [show 3*b=b*3 by ring,←Nat.mul_add,Nat.sub_add_cancel (by omega : 3≤b)]
      have h2 : D*(D+1)=4*(b*b)+18*b+20 := by dsimp[D]; ring
      have h3 : M=5*(b*b)+15*b := by dsimp[M]; ring
      omega
    have hq : D≤q := (Nat.le_div_iff_mul_le hD).mpr hProd
    have hqm : q*(D+1)≤M := (Nat.le_div_iff_mul_le hD).mp le_rfl
    have hq1 : q+1≤M/D := by
      apply (Nat.le_div_iff_mul_le hD0).mpr
      rw [Nat.add_mul,one_mul]
      rw [Nat.mul_add,mul_one] at hqm
      omega
    have hE1 := deficit_eq_floor0258 hs1
    have hE2 := deficit_eq_floor0258 hs2
    have hL : L 5 b=b+3 := by unfold L; omega
    rw [hL,show b+3+(b+1)=D by dsimp[D];omega] at hE1
    rw [hL,show b+3+(b+2)=D+1 by dsimp[D];omega] at hE2
    change deficit 5 b (b+1)=M/D at hE1
    change deficit 5 b (b+2)=q at hE2
    have hR1 := (strict_rank_range0143 hs1).2
    have hR2 := (strict_rank_range0143 hs2).2
    unfold deficit at hE1 hE2
    omega
  · have h : b=5 ∨ b=6 := by omega
    rcases h with rfl|rfl <;> decide +kernel

theorem five_lower_clamp_singleton0258 {b c : Nat} (hs : Strict 5 b c)
    (hLo : smallRankLow0225 5 b (expected 5 b c)=b+1) : c=b+1 := by
  have hi := five_first_rank_strict_jump0258 hs.ordered₁
  have hbc := hs.ordered₂
  by_contra! hc
  let r := expected 5 b c
  have hR : 0<r ∧ r<5*b := strict_rank_range0143 hs
  obtain ⟨hl,hh⟩ := (small_deficit_plateau_interval0143 hs hR.1 hR.2).mp (rfl : expected 5 b c=r)
  have hLow : (r-1)*L 5 b/(5*b-r+1)+1≤b+1 := hLo ▸ le_max_right _ _
  have hs1 : Strict 5 b (b+1) := ⟨hs.first,hs.ordered₁,by omega,by have := hs.upper;omega⟩
  have hs2 : Strict 5 b (b+2) := ⟨hs.first,hs.ordered₁,by omega,by have := hs.upper;omega⟩
  have he1 := (small_deficit_plateau_interval0143 hs1 hR.1 hR.2).mpr ⟨hLow,le_trans (by omega) hh⟩
  have he2 := (small_deficit_plateau_interval0143 hs2 hR.1 hR.2).mpr ⟨by omega,le_trans (by omega) hh⟩
  omega

#print axioms five_first_rank_strict_jump0258
#print axioms five_lower_clamp_singleton0258
end RectangularH3.Backwards107
