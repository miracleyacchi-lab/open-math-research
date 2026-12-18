import SeamDonorWidths193

/-! Quantitative late mixed width, in signed arithmetic to preserve the
paper's equality without a Nat subtraction side condition. -/
namespace RectangularH3.SmallWide

theorem seam_late_mixed_width193 {a : ℕ} [NeZero a] (h : ZMod a) (b m D : ℕ)
    (hD : (D:ℤ)=2*(m:ℤ)-b)
    (hΔ : (3:ℝ)/2<3*((b:ℝ)-m-(h.val:ℝ)/(a:ℝ))-b)
    (C : ZMod a → ℕ) (sh : ℕ)
    (hshift : ∀ i, let u := seamMechanical193 h
      let d := D+u i+u (i+1)
      let q := (C i+sh)/d
      let r := (C i+sh)%d
      r=0 ∨ q+2≤r) :
    ∀ i : ZMod a, let u := seamMechanical193 h
      let d := D+u i+u (i+1)
      let q := (C i+sh)/d
      let r := (C i+sh)%d
      let p : ℤ := (m:ℤ)+u i-q-1
      r=0 ∨ (d:ℤ) < p-d+r := by
  intro i
  let u := seamMechanical193 h
  let d := D+u i+u (i+1)
  let q := (C i+sh)/d
  let r := (C i+sh)%d
  let p : ℤ := (m:ℤ)+u i-q-1
  let K (j : ZMod a) : ℤ := (b:ℤ)-m-u j
  change r=0 ∨ (d:ℤ)<p-d+r
  rcases hshift i with hzero|hr
  · exact Or.inl hzero
  right
  have hwidth : (b:ℤ)-K i-K (i+1)<K (i+3) := seam_third_next_width193 h i b m hΔ
  have hd : (d:ℤ)=(b:ℤ)-K i-K (i+1) := by
    dsimp only [d,K]
    push_cast
    omega
  have hp : p-(d:ℤ)+(r:ℤ)=K (i+1)-(q:ℤ)-1+r := by
    rw [hd]
    dsimp only [p,K]
    omega
  have hgap : (q:ℤ)+2≤r := by exact_mod_cast hr
  have h1 : (u (i+1):ℤ)≤1 := by exact_mod_cast seamMechanical_bit193 h (i+1)
  have h3 : 0≤(u (i+3):ℤ) := Int.natCast_nonneg _
  have hK : K (i+3)≤K (i+1)+1 := by dsimp only [K]; omega
  rw [hp,hd]
  omega

#print axioms seam_late_mixed_width193
end RectangularH3.SmallWide
