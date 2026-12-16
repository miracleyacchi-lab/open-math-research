import WideRateArithmetic36
import WideDilation36
import WideSymmetricFinal36

/-! All rational third-axis rates. There is no bound on the
denominator, numerator, or their ratio. Instead a quantitative
height/width condition pays for one lifted chart.
The uniform bound is sufficient, not asserted necessary. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c q p s e n k : ℕ}

theorem rate_piece (hq : 2≤q) (hs : 1≤s) (he : q≤e)
    (hn : 1≤n) (hn' : n≤q) :
    ∃ y : ℕ, Ribbon (e*s+2) q (q+s) (e*n) (q-n) y := by
  have G := dilated_piece hs (by omega : 1≤e) rfl hn
    (by rw [Nat.one_mul];exact hn' : 1*n≤q) (by rw [Nat.one_mul];exact rate_room hq he hn s)
  simpa only [Nat.one_mul] using G

theorem rate_seed (hq : 2≤q) (hs : 1≤s) (he : q≤e) :
    ∃ W : ℕ, q+s≤W ∧ W≤e*(q+s) ∧ ∃ y : ℕ,
      (q*(e*s+2)-(q+s))*W=(q+s)*(e*s+2-2)+q*(q+s+y) ∧
      NatRealized (e*s+2) q W (q+s) 0 y 0 := by
  obtain ⟨t,n,hn,hn',hm,hu,hv⟩ := rate_owner_plan hq s
  obtain ⟨y,g⟩ := rate_piece hq hs he (le_refl 1) (by omega)
  obtain ⟨z,f⟩ := rate_piece hq hs he hn hn'
  have G := (g.times t (by omega)).add f hm.le
  rw [hm,show t*(e*1)+e*n=e*(t+n) by ring] at G
  exact ⟨e*(t+n),hu.trans (Nat.mul_le_mul_right _ he),
    Nat.mul_le_mul_left e hv,_,G.finish⟩

theorem rate_progression (H : Strict a b c) (hq : 2≤q) (hs : 1≤s)
    (he : q≤e) (ha : a=e*s+2+q*k) (hb : e*(q+s)≤b) (hc : q∣c)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨W,hl,hu,g⟩ := rate_seed hq hs he
  have hx := Nat.le_mul_of_pos_right e hs
  have hy := Nat.le_mul_of_pos_left s (show 0<e by omega)
  have hD : q+(q+s)≤q*(e*s+2) := by
    have := Nat.le_mul_of_pos_left (e*s) (show 0<q by omega)
    rw [Nat.mul_add]
    omega
  have hd : q+(q+s)≤W*q := by
    have := Nat.mul_le_mul_left W hq
    omega
  exact lifted_transposed H (by omega) (by omega) (by omega) hD
    (hu.trans hb) (by omega) hd (by omega) ha g hc hr

theorem all_rates (H : Strict a b c) (hq : 2≤q) (hs : 1≤s)
    (hcop : Nat.Coprime q s) (ha : 2*q*s+2≤a) (hb : 2*q*(q+s)≤b)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨e,k,he,he',hk⟩ := rate_residue hq hs hcop ha
  have hc : q∣s*c := by
    refine ⟨expected a b c-c,?_⟩
    rw [Nat.mul_sub,hr,Nat.add_mul,Nat.add_sub_cancel_left]
  exact rate_progression H hq hs he hk
    ((Nat.mul_le_mul_right _ he'.le).trans hb) (hcop.dvd_of_dvd_mul_left hc) hr

/-- No external width gate after 2pq+2. The integral case q=1
is included and uses the original integral-third theorem. -/
theorem arbitrary_rate (H : Strict a b c) (hq : 0<q)
    (hcop : Nat.Coprime q p) (ha : 2*q*p+2≤a)
    (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  by_cases hi : q=1
  · subst q
    rw [Nat.one_mul,Nat.mul_comm p c] at hr
    exact integral_third H ⟨p,hr⟩
  have h := Nat.mul_lt_mul_of_pos_left (first_ratio_bounds H).1 hq
  rw [hr] at h
  have hp : q<p := Nat.lt_of_mul_lt_mul_right h
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hp.le
  refine all_rates H (by omega) (show 1≤s by omega)
    (Nat.coprime_self_add_right.mp hcop) ?_ ?_ hr
  · have := Nat.mul_le_mul_left (2*q) (show s≤q+s by omega)
    omega
  · have := H.ordered₁
    omega

#print axioms rate_piece
#print axioms rate_seed
#print axioms rate_progression
#print axioms all_rates
#print axioms arbitrary_rate
end RectangularH3.Wide29
