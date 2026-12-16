import WideDilatedTiling36
import WideDilation36
import WideGeneral36

/-! Shorten the exact anchor by paying a common divisor g of the
excess m·g and the height gap e·g. This is particularly useful
near the upper end of (1,2), where the old cutoff can disappear. -/
namespace RectangularH3.Wide29
open Split26
variable {a b c q g m e s k W y : ℕ}

theorem dilated_seed (hg : 1≤g) (he : 2≤e) (hm : 1≤m) (hme : m≤e)
    (hq : m*g+2≤q) (hmod : q%m≤q/m+g) :
    ∃ y : ℕ, (q*(e*g+2)-(q+m*g))*(e*(q-g))=(q+m*g)*(e*g+2-2)+q*(q+m*g+y) ∧
      NatRealized (e*g+2) q (e*(q-g)) (q+m*g) 0 y 0 := by
  obtain ⟨n,u,v,hn,hu,ht,hr,hv,h⟩ := dilated_tile hm hg hq hmod
  have hgq : g≤q := (Nat.le_mul_of_pos_left g hm).trans (by omega)
  obtain ⟨z,f⟩ := dilated_piece hg (by omega : 1≤e) rfl hn hr
    (dilated_room hg he rfl hme hn h)
  have hj := dilated_tally hgq hu ht hr hv
  rcases hv with hv|hv
  · subst v
    rw [Nat.zero_mul,Nat.add_zero] at hj ht
    have G := f.times u hj.le
    rw [hj,show u*(e*n)=e*(q-g) by rw [←ht];ring] at G
    exact ⟨_,G.finish⟩
  have hc : q≤m*(n+1)+(n+1)+m+g := by rw [Nat.mul_succ];omega
  obtain ⟨z',f'⟩ := dilated_piece hg (by omega : 1≤e) rfl
    (by omega : 1≤n+1) hv (dilated_room hg he rfl hme (by omega) hc)
  have G := (f.times u (by omega)).add (f'.times v (by omega)) hj.le
  rw [hj,show u*(e*n)+v*(e*(n+1))=e*(q-g) by rw [←ht];ring] at G
  exact ⟨_,G.finish⟩

theorem lift_by_excess (hq : 0<q) (ha : s+2≤a) (hw : s+2≤W)
    (he : (q*a-(q+s))*W=(q+s)*(a-2)+q*(q+s+y))
    (g : NatRealized a q W (q+s) 0 y 0) (k : ℕ) :
    ∃ z : ℕ, (q*(a+q*k)-(q+s))*W=(q+s)*(a+q*k-2)+q*(q+s+z) ∧
      NatRealized (a+q*k) q W (q+s) 0 z 0 := by
  have h (u : ℕ) (hu : s+2≤u) : q+s≤q*u := by
    have h₁ := Nat.mul_le_mul_left q hu
    have h₂ := Nat.le_mul_of_pos_left s hq
    rw [Nat.mul_add] at h₁
    omega
  let D := W*q-(q+s)
  have hd : D+(q+s)=W*q := Nat.sub_add_cancel (by rw [Nat.mul_comm W q];exact h W hw)
  have H : NatRealized W q (q*k) 0 0 (D*k) (q+s) :=
    Poles.excess_band hq hw hd (by apply le_of_eq;ring)
  have G := realized_nat_split q W a (q*k) (q+s) 0 y (D*k) 0 0 0
    (realized_bc (realized_ab g)) (by rw [Nat.zero_add];exact realized_ab H)
  exact ⟨_,lifted_cost (by omega) (h a ha) hd he k,realized_ab (realized_bc G)⟩

theorem dilated_critical (H : Strict a b c) (hg : 1≤g) (he : 2≤e)
    (hm : 1≤m) (hme : m≤e) (hq : m*g+2≤q) (hmod : q%m≤q/m+g)
    (ha : a=e*g+2+q*k) (hw : e*(q-g)≤b) (hk : k=0 ∨ m*g+2≤e*(q-g))
    (hc : q∣c) (hr : q*expected a b c=(q+m*g)*c) :
    GridSpan a b c (expected a b c) := by
  have h₀ := Nat.mul_le_mul_right g hme
  refine excess_at H hq (by omega) hw ?_ hc hr
  rw [ha]
  have G := dilated_seed hg he hm hme hq hmod
  rcases hk with hk|hk
  · rw [hk,Nat.mul_zero,Nat.add_zero];exact G
  obtain ⟨y,hy,g⟩ := G
  exact lift_by_excess (by omega) (by omega) hk hy g k

theorem factor_excess (H : Strict a b c) (hs : 1≤s) (he : 2≤e)
    (hq : s+2≤q) (ha : a=e*s+2+q*k) (hw : e*(q-s)≤b)
    (hk : k=0 ∨ s+2≤e*(q-s)) (hc : q∣c)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  exact dilated_critical H hs he (le_refl 1) (by omega) (by rwa [Nat.one_mul])
    (by have := Nat.mod_lt q (show 0<1 by decide);omega) ha hw (by rwa [Nat.one_mul]) hc (by rwa [Nat.one_mul])

/-- The width test, allocation congruence and high threshold all drop
out at once in this range. -/
theorem near_two (H : Strict (e*s+2) b c) (hs : 1≤s) (he : 2≤e)
    (hq : s+2≤q) (hu : q≤2*s) (hc : q∣c)
    (hr : q*expected (e*s+2) b c=(q+s)*c) :
    GridSpan (e*s+2) b c (expected (e*s+2) b c) := by
  have hl := Nat.mul_le_mul_left e (show q-s≤s by omega)
  have hb := H.ordered₁
  exact factor_excess (k:=0) H hs he hq (by simp) (by omega) (.inl rfl) hc hr

#print axioms dilated_seed
#print axioms lift_by_excess
#print axioms dilated_critical
#print axioms factor_excess
#print axioms near_two
end RectangularH3.Wide29
