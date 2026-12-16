import WideHighArithmetic36
import WideDilation36
import WideSymmetricFinal36

/-! High-rate cutoff with no extra b gate. Crucially the least CRT
representative may be one. In that case unit strips do not have enough
room and the owner budget has to be re-solved with strips of length two. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c q s e n t j W k : ℕ}

theorem high_strip (hq : 4≤q) (hs : q≤s) (he : 1≤e) (hn : 1≤n)
    (hn' : n≤q) (he' : 2≤e ∨ 2≤n) :
    ∃ y : ℕ, Ribbon (e*s+2) q (q+s) (e*n) (q-n) y := by
  have G := dilated_piece (by omega : 1≤s) he rfl hn
    (by rw [Nat.one_mul];exact hn' : 1*n≤q)
    (by rw [Nat.one_mul];exact high_room hq hs he hn he')
  simpa only [Nat.one_mul] using G

theorem high_join (hq : 4≤q) (hs : q≤s) (he : 1≤e)
    (hj : 1≤j) (he' : 2≤e ∨ 2≤j) (hn : j≤n) (hn' : n≤q)
    (hm : t*(q-j)+(q-n)=q+s) (hb : e*(t*j+n)≤b) :
    ∃ W : ℕ, W≤b ∧ q+(q+s)≤W*q ∧ ∃ y : ℕ,
      (q*(e*s+2)-(q+s))*W=(q+s)*(e*s+2-2)+q*(q+s+y) ∧
      NatRealized (e*s+2) q W (q+s) 0 y 0 := by
  obtain ⟨y,g⟩ := high_strip hq hs he hj (by omega) he'
  obtain ⟨z,f⟩ := high_strip hq hs he (by omega : 1≤n) hn' (by omega)
  have G := (g.times t (by omega)).add f hm.le
  have h₁ : 2≤e*j := by
    have h₂ := Nat.le_mul_of_pos_left j he
    have h₃ := Nat.le_mul_of_pos_right e hj
    omega
  have h₂ := Nat.mul_le_mul_left t (Nat.sub_le q j)
  have h₃ := Nat.mul_le_mul_right q (show t+2≤t*(e*j)+e*n by
    have h₄ := Nat.mul_le_mul_left t h₁
    have h₅ := Nat.mul_le_mul_left e hn
    omega)
  rw [Nat.add_mul t 2] at h₃
  rw [hm] at G
  rw [show e*(t*j+n)=t*(e*j)+e*n by ring] at hb
  exact ⟨_,hb,by omega,_,G.finish⟩

theorem high_seed (hq : 4≤q) (hs : q≤s) (he : 1≤e)
    (hb : e*s+2≤b) (hb' : 2*s+2≤b) :
    ∃ W : ℕ, W≤b ∧ q+(q+s)≤W*q ∧ ∃ y : ℕ,
      (q*(e*s+2)-(q+s))*W=(q+s)*(e*s+2-2)+q*(q+s+y) ∧
      NatRealized (e*s+2) q W (q+s) 0 y 0 := by
  by_cases h : e=1
  · obtain ⟨t,n,hn,hn',hm,hw⟩ := high_two_plan hq hs
    apply high_join hq hs he (by decide : 1≤2) (.inr le_rfl) hn hn' hm
    rw [h,Nat.one_mul,Nat.mul_comm t 2];omega
  obtain ⟨t,n,hn,hn',hm,hw⟩ := high_one_plan hq hs
  apply high_join hq hs he (le_refl 1) (.inl (by omega)) hn hn' hm
  rw [Nat.mul_one]
  exact (Nat.mul_le_mul_left e hw).trans (by omega)

theorem high_progression (H : Strict a b c) (hq : 4≤q) (hs : q≤s)
    (he : 1≤e) (ha : a=e*s+2+q*k) (hb : 2*s+2≤b) (hc : q∣c)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  have hab := H.ordered₁
  have hx := Nat.le_mul_of_pos_left s he
  have hD : q+(q+s)≤q*(e*s+2) := by
    have := Nat.le_mul_of_pos_left (e*s) (show 0<q by omega)
    rw [Nat.mul_add]
    omega
  obtain ⟨W,hw,hd,G⟩ := high_seed hq hs he (by omega : e*s+2≤b) hb
  by_cases h : q≤W
  · exact lifted_transposed H (by omega) (by omega) (by omega) hD
      hw h hd (by omega) ha G hc hr
  obtain ⟨y,hy,g⟩ := G
  let D := q*(e*s+2)-(q+s)
  have hD' : q≤D := by unfold D;omega
  have h₁ : D+(q+s)=(e*s+2)*q := by
    rw [Nat.mul_comm (e*s+2)];unfold D;omega
  have h₂ : NatRealized (e*s+2) q q 0 0 D (q+s) :=
    Poles.arm_band (by omega) (by omega) hD' h₁ (by omega) (Nat.mul_comm _ _).le
  have J := realized_nat_split (e*s+2) q W q (q+s) 0 0 0 y D 0 g
    (by rw [Nat.zero_add];exact h₂)
  refine lifted_transposed (W:=W+q) H (by omega) (by omega) (by omega) hD
    (by omega) (by omega) (hd.trans (Nat.mul_le_mul_right q (by omega)))
    (by omega) ha ⟨y+D,?_,J⟩ hc hr
  rw [Nat.mul_add _ W q,hy]
  unfold D
  ring

/-- All high reduced rates qR=(q+s)c at s≥q, without a width
cutoff. The first-axis sufficient condition is a≥q·s+2. -/
theorem high_rates (H : Strict a b c) (hq : 4≤q) (hs : q≤s)
    (hcop : Nat.Coprime q s) (ha : q*s+2≤a) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨e,k,he,_,hk⟩ := small_residue (a:=a) (by omega : 2≤q) (by omega : 1≤s) hcop
    (le_refl 1) (by omega) (by rwa [Nat.add_sub_cancel])
  have hc : q∣s*c := by
    refine ⟨expected a b c-c,?_⟩
    rw [Nat.mul_sub,hr,Nat.add_mul,Nat.add_sub_cancel_left]
  have hl := Nat.mul_le_mul_right s (show 2≤q by omega)
  have hab := H.ordered₁
  exact high_progression H hq hs he hk (by omega) (hcop.dvd_of_dvd_mul_left hc) hr

#print axioms high_strip
#print axioms high_join
#print axioms high_seed
#print axioms high_progression
#print axioms high_rates
end RectangularH3.Wide29
