import AxisRationalProfile
import AxisFractionGrid

/-! The full row periods and the last, possibly truncated period.
The integer floor loss is incurred just once, not once per packet. -/
namespace RectangularH3.AxisGraph
noncomputable section
variable {a b c R d h j q u z g : ℕ}

theorem rational_cost (hh : 0 < h) (hc : R*h ≤ (R-c)*((q+1)*h+u)) :
    R ≤ (R-c)/h*((q+1)*h+u) + (R-c)%h*(q+1) + (R-c)%h*u/h := by
  let D := R-c
  let n := (q+1)*h+u
  let K := D/h*n + D%h*(q+1)
  have hs : K*h+D%h*u = D*n := by
    calc
      _ = (D%h + h*(D/h))*n := by dsimp [K,n]; ring
      _ = _ := by rw [Nat.mod_add_div]
  have he : R-K ≤ D%h*u/h := by
    apply (Nat.le_div_iff_mul_le hh).mpr
    rw [Nat.sub_mul]
    change R*h ≤ D*n at hc
    omega
  change R ≤ K+D%h*u/h
  exact Nat.sub_le_iff_le_add'.mp he

theorem rational_span (ha : 4 ≤ a) (hb : a ≤ b) (hbc : b < c) (hc : c ≤ R)
    (hR : a*b=R+(L a b+d)) (hh : 2 ≤ h) (hd : 2*h ≤ d)
    (hL : d*q+z ≤ L a b) (hq : h+u+1 ≤ q) (hz : z ≤ q+1) (hu : 1 ≤ u)
    (hcost : d*u ≤ z*h) (hN : (q+1)*h+u ≤ b)
    (hfit : R*h ≤ (R-c)*((q+1)*h+u)) : ComplexSpan a b c R := by
  let D := R-c
  let n := (q+1)*h+u
  let j := D%h
  let v := j*u/h
  have hcap : R ≤ D/h*n + j*(q+1)+v := rational_cost (by omega) hfit
  have hnR : n ≤ R := hN.trans (by omega)
  have hje : D/h*h+j = D := by rw [Nat.mul_comm,add_comm]; exact Nat.mod_add_div _ _
  have hjh : j ≤ h := (Nat.mod_lt _ (by omega : 0<h)).le
  have hv : v ≤ u := by
    have h0 := Nat.mul_le_mul_right u hjh
    calc
      _ ≤ h*u/h := Nat.div_le_div_right h0
      _ = _ := Nat.mul_div_cancel_left u (by omega)
  have full : Block a b R n h := block_profile ha hR
    (rational_profile ha (by omega) hd hL hq hz hu hcost hN)
  by_cases h0 : v=0
  · let T := Fin (D/h) ⊕ Fin j
    let N : T → ℕ := Sum.elim (fun _ => n) (fun _ => q+1)
    let H : T → ℕ := Sum.elim (fun _ => h) (fun _ => 1)
    have hqb := (widths ha hb (show 3≤d by omega) (by omega : 2≤q) (by omega)).1
    apply assemble N H
    · rintro (i|i) <;> simp only [N,Sum.elim_inl,Sum.elim_inr] <;> omega
    · simp only [H,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      rw [hje]
      exact (Nat.add_sub_of_le hc).le
    · simp only [N,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    · rintro (i|i)
      · exact full
      · exact single_block ha hb (by omega : 3≤d) hR (by omega : 2≤q) (by omega)
  · have hj : 1 ≤ j := by
      by_contra! he
      have hh0 : j = 0 := by omega
      exact h0 (by simp [v,hh0])
    have hc' : d*v ≤ z*j := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<h)
      calc
        _ = d*(h*v) := by ring
        _ ≤ d*(j*u) := Nat.mul_le_mul_left d (Nat.mul_div_le _ _)
        _ = d*u*j := by ring
        _ ≤ z*h*j := Nat.mul_le_mul_right _ hcost
        _ = _ := by ring
    have hs : (q+1)*j+v ≤ b := (Nat.add_le_add (Nat.mul_le_mul_left _ hjh) hv).trans hN
    have tail : Block a b R ((q+1)*j+v) j :=
      block_profile ha hR (rational_profile ha hj (by omega) hL (by omega) hz
        (Nat.pos_of_ne_zero h0) hc' hs)
    let T := Option (Fin (D/h))
    let N (t : T) := t.elim ((q+1)*j+v) (fun _ => n)
    let H (t : T) := t.elim j (fun _ => h)
    apply assemble N H
    · rintro (_|i) <;> simp only [N,Option.elim] <;> omega
    · simp only [H,T,Fintype.sum_option,Option.elim,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      rw [add_comm j,hje]
      exact (Nat.add_sub_of_le hc).le
    · simp only [N,T,Fintype.sum_option,Option.elim,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      rw [Nat.mul_comm (q+1) j]
      omega
    · rintro (_|i)
      · exact tail
      · exact full

theorem strict_rational (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hg : 2 ≤ g) (hh : 2 ≤ h) (hd : d=g*h) (hL : L a b=d*q+g*u)
    (hq : h+u+1 ≤ q) (hz : g*u ≤ q+1) (hu : 1 ≤ u)
    (hN : (q+1)*h+u ≤ b) : GridSpan a b c (expected a b c) := by
  let R := expected a b c
  have ha := hs.first
  have hd' : 2*h ≤ d := hd ▸ Nat.mul_le_mul_right h hg
  obtain ⟨hc,hb⟩ := budget hs (by omega : 0<d) hE
  have hR : a*b=R+(L a b+d) := by unfold deficit at hE; unfold R; omega
  apply grid_of_complex
  apply rational_span ha hs.ordered₁ hs.ordered₂ hc hR hh hd' hL.ge hq hz hu _ hN
  · have h1 : R*d ≤ (R-c)*(L a b+d) := by
      rw [Nat.sub_mul,Nat.mul_add R,Nat.mul_comm c]
      change (L a b+d)*c ≤ R*L a b at hb
      omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<g)
    rw [hL,hd] at h1
    change g*(R*h) ≤ g*((R-c)*((q+1)*h+u))
    convert h1 using 1 <;> ring
  · rw [hd]
    exact le_of_eq (by ring)

#print axioms strict_rational
end
end RectangularH3.AxisGraph
