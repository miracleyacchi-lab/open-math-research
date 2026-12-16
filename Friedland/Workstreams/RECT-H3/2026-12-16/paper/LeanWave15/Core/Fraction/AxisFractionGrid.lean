import AxisFractionProfile
import AxisGraphRemainder

/-! A full critical fractional packing, including the underfilled tail. -/
namespace RectangularH3.AxisGraph
variable {a b c R d g h q : ℕ}

theorem single_block (ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d)
    (hR : a*b=R+(L a b+d)) (hq : 2 ≤ q) (h : d*q ≤ L a b) :
    Block a b R (q+1) 1 := by
  intro s
  obtain ⟨x,y,H⟩ := marked_direct ha hb hd hR hq h (by simp) s
  refine ⟨fun _ _ => 1,x,y,?_⟩
  intro F hF hs
  exact H _ hF (fun j i => by simpa only [one_mul] using hs 0 j i)

theorem fraction_cost (hg : 2 ≤ g) (hh : 2 ≤ h) (hd : d = g*h)
    (hL : L a b = d*q+g) (hc : c ≤ R) (hb : (L a b+d)*c ≤ R*L a b) :
    R ≤ (R-c)*(q+1) + (R-c)/h := by
  have h1 : d*c ≤ (R-c)*L a b := by
    rw [Nat.sub_mul]
    rw [Nat.add_mul,Nat.mul_comm (L a b)] at hb
    omega
  rw [hL,hd] at h1
  have h2 : g*(c*h) ≤ g*((R-c)*q*h+(R-c)) := by
    convert h1 using 1 <;> ring
  have h3 := Nat.le_of_mul_le_mul_left h2 (by omega : 0<g)
  have h4 : c-(R-c)*q ≤ (R-c)/h := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<h)).mpr
    rw [Nat.sub_mul]
    omega
  rw [Nat.mul_add,mul_one]
  omega

theorem strict_fraction (hs : Strict a b c) (hE : deficit a b c = L a b+d)
    (hg : 2 ≤ g) (hh : 2 ≤ h) (hd : d = g*h) (hL : L a b=d*q+g)
    (hq : h+2 ≤ q) (hsmall : g ≤ q+1) (hN : (q+1)*h+1 ≤ b) :
    GridSpan a b c (expected a b c) := by
  let R := expected a b c
  let D := R-c
  have ha := hs.first
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  have hd3 : 3 ≤ d := by have := Nat.mul_le_mul hg hh; omega
  obtain ⟨hc,hb'⟩ := budget hs (by omega : 0<d) hE
  have hR : a*b=R+(L a b+d) := by unfold deficit at hE; unfold R; omega
  have hcap : R ≤ D*(q+1)+D/h := fraction_cost hg hh hd hL hc hb'
  have hp := fraction_profile ha hg hd hL.ge hq hsmall hN
  have hqb := (widths ha hb hd3 (by omega : 2≤q) (by omega)).1
  let T := Fin (D/h) ⊕ Fin (D%h)
  let n : T → ℕ := Sum.elim (fun _ => (q+1)*h+1) (fun _ => q+1)
  let j : T → ℕ := Sum.elim (fun _ => h) (fun _ => 1)
  have he : D/h*h + D%h = D := by rw [Nat.mul_comm,add_comm,Nat.mod_add_div]
  apply grid_of_complex
  apply assemble n j
  · rintro (i|i) <;> simp only [n,Sum.elim_inl,Sum.elim_inr] <;> omega
  · simp only [j,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    rw [he]
    exact Nat.add_sub_of_le hc |>.le
  · simp only [n,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    refine hcap.trans_eq ?_
    calc
      _ = (D/h*h + D%h)*(q+1)+D/h := by rw [he]
      _ = _ := by ring
  · rintro (i|i)
    · exact block_profile ha hR hp
    · exact single_block ha hb hd3 hR (by omega : 2≤q) (by omega)

#print axioms strict_fraction
end RectangularH3.AxisGraph
