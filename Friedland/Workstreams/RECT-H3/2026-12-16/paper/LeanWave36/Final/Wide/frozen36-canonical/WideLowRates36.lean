import WideHighArithmetic36
import WideDilatedFinal36
import WideSymmetricFinal36

/-! Low rates: use a height representative in [2,q+1]. If the raw
width cannot be lifted directly, first append a pure block of width q,
which is charged exactly at its proven sparse-arm capacity. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c q s e W k : ℕ}

theorem add_excess_width (hq : 0<q) (ha : s+2≤a)
    (seed : ∃ y : ℕ, (q*a-(q+s))*W=(q+s)*(a-2)+q*(q+s+y) ∧
      NatRealized a q W (q+s) 0 y 0) :
    ∃ y : ℕ, (q*a-(q+s))*(W+q)=(q+s)*(a-2)+q*(q+s+y) ∧
      NatRealized a q (W+q) (q+s) 0 y 0 := by
  obtain ⟨y,hy,g⟩ := seed
  let D := q*a-(q+s)
  have hd : D+(q+s)=a*q := by
    have h₁ := Nat.mul_le_mul_left q ha
    have h₂ := Nat.le_mul_of_pos_left s hq
    rw [Nat.mul_add] at h₁
    rw [Nat.mul_comm a q]
    unfold D;omega
  have G : NatRealized a q q 0 0 D (q+s) :=
    Poles.excess_band hq ha hd (Nat.mul_comm _ _).le
  have J := realized_nat_split a q W q (q+s) 0 0 0 y D 0 g
    (by rw [Nat.zero_add];exact G)
  refine ⟨y+D,?_,J⟩
  rw [Nat.mul_add _ W q,hy]
  unfold D;ring

theorem low_progression (H : Strict a b c) (hs : 1≤s) (he : 2≤e)
    (hq : s+2≤q) (ha : a=e*s+2+q*k) (hb : e*(q-s)≤b)
    (hb' : q+s+1≤b) (hc : q∣c) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  by_cases h : s+2≤e*(q-s)
  · exact factor_excess H hs he hq ha hb (.inr h) hc hr
  have h₁ := Nat.le_mul_of_pos_left s (show 0<e by omega)
  have G := dilated_seed hs he (le_refl 1) (by omega)
    (by rwa [Nat.one_mul] : 1*s+2≤q) (by have := Nat.mod_lt q (show 0<1 by decide);omega)
  rw [Nat.one_mul] at G
  obtain ⟨y,hy,g⟩ := add_excess_width (by omega) (by omega) G
  have J := lift_by_excess (by omega) (by omega) (by omega) hy g k
  rw [←ha] at J
  exact excess_at H hq (by omega) (by omega : e*(q-s)+q≤b) J hc hr

theorem low_rates (H : Strict a b c) (hs : 1≤s) (hq : s+2≤q)
    (hcop : Nat.Coprime q s) (ha : (q+1)*s+2≤a) (hb : (q+1)*(q-s)≤b)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨e,k,he,hu,hk⟩ := small_residue (a:=a) (j:=2) (by omega : 2≤q) hs hcop
    (by decide) (by omega) (by rw [show q+2-1=q+1 by omega];exact ha)
  have h₁ := Nat.le_mul_of_pos_right q hs
  have h₂ := H.ordered₁
  rw [Nat.add_mul,Nat.one_mul] at ha
  have hc : q∣s*c := by
    refine ⟨expected a b c-c,?_⟩
    rw [Nat.mul_sub,hr,Nat.add_mul,Nat.add_sub_cancel_left]
  exact low_progression H hs he hq hk
    ((Nat.mul_le_mul_right _ (show e≤q+1 by omega)).trans hb)
    (by omega) (hcop.dvd_of_dvd_mul_left hc) hr

theorem almost_two_progression (H : Strict a b c) (hs : 1≤s) (he : 2≤e)
    (hq : q=s+1) (ha : a=e*s+2+q*k) (hb : e*(q+1)≤b)
    (hc : q∣c) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  have h₁ := Nat.mul_le_mul_right s he
  have piece (n : ℕ) (hn : 1≤n) (hu : n≤q) :
      ∃ y : ℕ, Ribbon (e*s+2) q (q+s) (e*n) (q-n) y := by
    have hv := Nat.le_mul_of_pos_right e hn
    have h₂ := Nat.mul_le_mul_left (e*s+1) (show 2≤e*n by omega)
    rw [Nat.add_mul,Nat.one_mul] at h₂
    have G := dilated_piece hs (by omega : 1≤e) rfl hn
      (by rw [Nat.one_mul];exact hu : 1*n≤q)
      (by rw [Nat.one_mul];omega)
    simpa only [Nat.one_mul] using G
  obtain ⟨y,g⟩ := piece 1 le_rfl (by omega)
  obtain ⟨z,f⟩ := piece s hs (by omega)
  have G := (g.times 2 (by omega)).add f (by omega)
  rw [show 2*(q-1)+(q-s)=q+s by omega,
    show 2*(e*1)+e*s=e*(q+1) by rw [hq];ring] at G
  have h₃ := Nat.mul_le_mul_right (q+1) he
  have h₄ := Nat.mul_le_mul_right q (show 3≤e*(q+1) by omega)
  have h₅ := Nat.mul_le_mul_left q (show 3≤e*s+2 by omega)
  exact lifted_transposed H (by omega) (by omega) (by omega) (by omega : q+(q+s)≤q*(e*s+2))
    hb (by omega) (by omega) (by omega) ha ⟨_,G.finish⟩ hc hr

theorem almost_two (H : Strict a b c) (hs : 1≤s) (hq : q=s+1)
    (ha : (q+1)*s+2≤a) (hb : (q+1)*(q+1)≤b)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  have hcop : Nat.Coprime q s := by
    rw [hq,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  obtain ⟨e,k,he,hu,hk⟩ := small_residue (a:=a) (j:=2) (by omega : 2≤q) hs hcop
    (by decide) (by omega) (by rw [show q+2-1=q+1 by omega];exact ha)
  have hc : q∣s*c := by
    refine ⟨expected a b c-c,?_⟩
    rw [Nat.mul_sub,hr,Nat.add_mul,Nat.add_sub_cancel_left]
  exact almost_two_progression H hs he hq hk
    ((Nat.mul_le_mul_right _ (show e≤q+1 by omega)).trans hb)
    (hcop.dvd_of_dvd_mul_left hc) hr

#print axioms add_excess_width
#print axioms low_progression
#print axioms low_rates
#print axioms almost_two_progression
#print axioms almost_two
end RectangularH3.Wide29
