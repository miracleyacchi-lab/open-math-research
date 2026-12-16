import EasySeedPropagation
import GlobalEasyG59
import BinaryThroughEight
import PlateauEndpoint

/-! A single exact first-tick seed transfers through its easy short-axis
rank plateau. No wider rank witness or extra matrix computation is used. -/
namespace RectangularH3.ShortPlateau

theorem grid_on_easy_plateau {a u e t j k : ℕ} (ha : 2≤a) (hu : u+2<a)
    (hj : j≤k) (hr : ∀ m, j≤m → m≤k →
      expected a (e+2*m) (e+2*m+u) = t+a*m)
    (heasy : EasyWidth a (e+2*k) u (t+a*k))
    (seed : SpanAt a (e+2*j) (e+2*j+u)) :
    GridSpan a (e+2*k) (e+2*k+u) (expected a (e+2*k) (e+2*k+u)) :=
  grid_of_complex (from_easy_seed ha hu hj hr heasy seed (G59.easy_width_two ha))

def EasyShortEight (a b c : ℕ) : Prop :=
  let u := c-b
  let r := expected a b c
  let e := a+(b-a)%2
  let k := (b-a)/2
  let t := r-a*k
  let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  u+2<a ∧ EasyWidth a b u r ∧ e+2*j≤8

theorem grid_of_easy_short_eight {a b c : ℕ} (hs : Strict a b c)
    (hcheck : EasyShortEight a b c) : GridSpan a b c (expected a b c) := by
  let u := c-b
  let e := a+(b-a)%2
  let k := (b-a)/2
  let r := expected a b c
  let t := r-a*k
  let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  change u+2<a ∧ EasyWidth a b u r ∧ e+2*j≤8 at hcheck
  obtain ⟨hu,hw,hWidth⟩ := hcheck
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have he : a≤e := by dsimp [e]; omega
  have eB : b = e+2*k := by dsimp [e,k]; omega
  have hcu : c = b+u := by dsimp [u]; omega
  obtain ⟨t',_,_,hj,hR⟩ := direct_seed (e:=e) (k:=k) hu he
  have hk₀ := hR k hj le_rfl
  rw [← eB,← hcu] at hk₀
  have ht : t'=t := by dsimp [t,r]; omega
  subst t'
  change j≤k at hj
  change ∀ l, j≤l → l≤k → _ at hR
  have hS : Strict a (e+2*j) (e+2*j+u) :=
    short_strict_of_gap ha (by omega) (by dsimp [u]; omega) hu
  have hseed := complex_of_grid (grid_through_eight _ _ _ hS hWidth)
  have hEasy : EasyWidth a (e+2*k) u (t+a*k) := by
    rwa [← eB,← hk₀]
  have hgrid := grid_on_easy_plateau (by omega : 2≤a) hu hj hR hEasy hseed
  rwa [← eB,← hcu] at hgrid

#print axioms grid_on_easy_plateau
#print axioms grid_of_easy_short_eight
end RectangularH3.ShortPlateau
