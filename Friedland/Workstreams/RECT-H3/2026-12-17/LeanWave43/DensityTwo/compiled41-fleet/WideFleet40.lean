import WideForestFlow39
import PairDualSupply39
import Early35Ribbon

/-! Two-axis payout. Unlike a one-sided extension, the seed axes
need not be congruent to a and b. The only geometric seed here is
the already constructed seven-row chart (or the six-row one).
Every terminal conclusion is about the original integer grid. -/
namespace RectangularH3.Wide29.Forest39.Fleet
open Middle34 Split26
variable {a b c s j δ q p A W R l h : ℕ}

theorem fitted (G : Scaled A q p 1 W) (hA : 3≤A) (hW : 3≤W)
    (ha : A≤a) (hb : W≤b) (hq : 0<q) (hp : q≤p)
    (h₁ : q+p≤A*q) (h₂ : q+p≤W*q)
    (vol : a*b*q ≤ p*(a+b-2)+q*R) : Fits a b R q p := by
  obtain ⟨y,h,g⟩ := G
  rw [Nat.mul_one] at h
  rw [Nat.mul_one,Nat.mul_one] at g
  have hz : A*W*q=p*(A+W-2)+q*(p+y) := by
    have ht : q*A-p+p=q*A := Nat.sub_add_cancel (by rw [Nat.mul_comm q A];omega)
    calc
      _ = (q*A-p+p)*W := by rw [ht];ring
      _ = _ := by
        rw [Nat.add_mul (q*A-p),h,show A+W-2=A-2+W by omega]
        ring
  exact fun _ => Pair39.Dual.perfect_piece hA hW ha hb hq hp h₁ h₂ hz
    (realized_bc g) vol

theorem invoice (hr : R+j*s+δ=(s+2-j)*b) (hj : j≤s+2)
    (cost : δ*q≤b+s) :
    (s+2)*b*q≤(j*q+1)*(s+2+b-2)+q*R := by
  have a : s+2-j+j=s+2 := Nat.sub_add_cancel hj
  have e : (s+2)*b*q = j*q*(b+s)+q*R+δ*q := by
    calc
      _ = (s+2-j+j)*b*q := by rw [a]
      _ = _ := by rw [Nat.add_mul,←hr];ring
  rw [e,show s+2+b-2=b+s by omega,Nat.add_mul,Nat.one_mul]
  omega

theorem pay (H : Strict (s+2) b c) (ht : 2*j<s+2) (hj : 1≤j)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (u : j+2≤A) (ha : A≤s+2) (hl : 2≤l)
    (hs : l≤h) (wide : h≤b+(A-2)) (width : A+j≤l)
    (price : δ*h≤b+s)
    (room : c≤c/l*h) (cap : c≤(expected (s+2) b c-j*c)*h)
    (G : ∀ q, l≤q → Scaled A q (j*q+1) 1 (q-(A-2))) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,_,_⟩ := Joint38.actual H ht he
  have cells (q : ℕ) (x : l≤q) (y : q≤h) :
      Fits (s+2) b (expected (s+2) b c) q (j*q+1) := by
    have a := Nat.mul_le_mul_right q u
    have w := Nat.mul_le_mul_right q (show j+2≤q-(A-2) by omega)
    have d := Nat.mul_le_mul_right q hj
    rw [Nat.add_mul] at a w
    exact fitted (G q x) (by omega) (by omega) ha (by omega) (by omega)
      (by omega) (by omega) (by omega) (invoice hr (by omega)
        ((Nat.mul_le_mul_left _ y).trans price))
  let k := min (c/l) (expected (s+2) b c-j*c)
  have lo : k*l≤c :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have hi : c≤k*h := by
    unfold k
    rcases le_total (c/l) (expected (s+2) b c-j*c) with e|e
    · rw [min_eq_left e];exact room
    rw [min_eq_right e];exact cap
  have v := H.ordered₂
  have hp : j*c≤expected (s+2) b c := by
    by_contra! no
    rw [Nat.sub_eq_zero_of_le no.le,Nat.zero_mul] at cap
    omega
  have d : k≤expected (s+2) b c-j*c := min_le_right _ _
  apply (Offset.batches cells hs lo hi).grid
  rw [Nat.mul_one]
  exact (Nat.add_le_add_left d (j*c)).trans (Nat.add_sub_of_le hp).le

theorem ribbon (q : ℕ) (hq : 7≤q) : Scaled 3 q (1*q+1) 1 (q-(3-2)) := by
  obtain ⟨y,w,H⟩ := Middle35.Ribbon.ribbon_core (s:=1) (q:=q) hq
  unfold Scaled
  simp only [Nat.one_mul,Nat.mul_one]
  exact ⟨y,Middle35.Ribbon.three_cost w,H⟩

theorem first (H : Strict (s+2) b c) (ha : 2≤s)
    (he : deficit (s+2) b c=b+s+δ) (hd : 2≤δ)
    (lo : 7≤h) (price : δ*h≤b+s)
    (room : c≤c/7*h) (cap : c≤(expected (s+2) b c-c)*h) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  have t := Nat.mul_le_mul_right h hd
  have lt := H.ordered₁
  exact pay (A:=3) (j:=1) (δ:=δ) H (by omega) le_rfl
    (by rw [Nat.one_mul];exact he) (by decide) (by omega)
    (by decide) lo (by omega) (by decide) price room (by rw [Nat.one_mul];exact cap) ribbon

theorem fleet (H : Strict (s+2) b c) (ha : 5≤s)
    (he : deficit (s+2) b c=2*(b+s)+δ) (hd : 2≤δ)
    (lo : 26≤h) (price : δ*h≤b+s)
    (room : c≤c/26*h) (cap : c≤(expected (s+2) b c-2*c)*h) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  have t := Nat.mul_le_mul_right h hd
  have lt := H.ordered₁
  exact pay (A:=7) H (by omega) (by decide) he (by decide) (by omega)
    (by decide) lo (by omega) (by decide) price room cap Flow.line7

theorem six (H : Strict 6 b c)
    (he : deficit 6 b c=2*(b+4)+δ) (hd : 2≤δ)
    (lo : 33≤h) (price : δ*h≤b+4)
    (room : c≤c/33*h) (cap : c≤(expected 6 b c-2*c)*h) :
    GridSpan 6 b c (expected 6 b c) := by
  have t := Nat.mul_le_mul_right h hd
  have lt := H.ordered₁
  exact pay (s:=4) (A:=6) H (by decide) (by decide) he (by decide) (by decide)
    (by decide) lo (by omega) (by decide) price room cap Flow.line6

theorem roomy (hc : 650≤c) (hh : 27≤h) : c≤c/26*h := by
  have w := Nat.div_add_mod c 26
  have t := Nat.mod_lt c (show 0<26 by decide)
  have y := Nat.mul_le_mul_left (c/26) hh
  omega

theorem enough (H : Strict (s+2) b c) (hs : 38≤s)
    (he : deficit (s+2) b c=2*(b+s)+δ) (width : 27*δ≤b+s) :
    650≤c := by
  by_contra! no
  have a := H.ordered₁
  have w := H.ordered₂
  obtain ⟨hr,_,hx⟩ := Joint38.actual H (by omega) he
  rw [Nat.add_sub_cancel] at hr
  have t := Nat.mul_le_mul hs (show 38≤b-2 by omega)
  rw [Nat.mul_sub,Nat.mul_comm s 2] at t
  have lo := Nat.mul_le_mul_right (b+s) (show 1396≤expected (s+2) b c by omega)
  have hi := Nat.mul_le_mul_left (2*(b+s)+δ+1) (show c≤649 by omega)
  omega

theorem corridor (H : Strict (s+2) b c) (hs : 38≤s)
    (he : deficit (s+2) b c=2*(b+s)+δ) (hd : 2≤δ)
    (hh : 27≤h) (price : δ*h≤b+s)
    (cap : c≤(expected (s+2) b c-2*c)*h) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  have w := (Nat.mul_le_mul_left δ hh).trans price
  rw [Nat.mul_comm δ 27] at w
  exact fleet H (by omega) he hd (by omega) price (roomy (enough H hs he w) hh) cap

/-- No restriction on the first-axis/denominator ratio, the size
of the offset, or the divisibility of c, R or a. -/
theorem divides (H : Strict (s+2) b c) (hs : 38≤s)
    (he : deficit (s+2) b c=2*(b+s)+δ) (hd : 2≤δ)
    (hh : 27≤h) (price : δ*h=b+s) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨_,hv,_⟩ := Joint38.actual H (by omega) he
  apply corridor H hs he hd hh price.le
  apply Nat.le_of_mul_le_mul_left _ (show 0<δ by omega)
  rw [show δ*((expected (s+2) b c-2*c)*h)=(expected (s+2) b c-2*c)*(b+s) by
    rw [←price];ring,Nat.sub_mul]
  rw [Nat.add_mul,show 2*(b+s)*c=2*c*(b+s) by ring] at hv
  omega

#print axioms enough
#print axioms corridor
#print axioms divides

#print axioms first
#print axioms fitted
#print axioms pay
#print axioms fleet
#print axioms six
end RectangularH3.Wide29.Forest39.Fleet
