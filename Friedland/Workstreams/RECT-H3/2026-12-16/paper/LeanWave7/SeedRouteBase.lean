import EasyShortGrid

/-! G59 can be applied to any easy point from its direct first-tick seed.
The only finite input is one actual witness per reachable easy offset. -/
namespace RectangularH3.ShortPlateau

def seedTick (a u e t : ℕ) : ℕ :=
  firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat

theorem from_ready_easy_seeds {a b u : ℕ} (ha : 2≤a) (hb : a≤b) (hu : u+2<a)
    (heasy : EasyWidth a b u (expected a b (b+u)))
    (seed : ∀ e t, (e=a ∨ e=a+1) → t≤expected a e (e+u) →
      0 < slope a e u t → EasyWidth a e u t →
      let j := seedTick a u e t
      expected a (e+2*j) (e+2*j+u)=t+a*j → SpanAt a (e+2*j) (e+2*j+u)) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  let e := a+(b-a)%2
  let k := (b-a)/2
  have hbe : b=e+2*k := by dsimp [e,k]; omega
  have hae : a≤e := by dsimp [e]; omega
  have he : e=a ∨ e=a+1 := by dsimp [e]; omega
  obtain ⟨t,ht,hs,hj,hr⟩ := direct_seed (e:=e) (k:=k) hu hae
  let j := seedTick a u e t
  change j≤k at hj
  change ∀ m, j≤m → m≤k → _ at hr
  have hE : EasyWidth a (e+2*k) u (t+a*k) := by
    rw [← hr k hj le_rfl,← hbe]
    exact heasy
  have hseed := seed e t he ht hs ((easy_tick (by omega)).mp hE) (hr j le_rfl hj)
  rw [hbe]
  exact grid_on_easy_plateau ha hu hj hr hE hseed

theorem seven_gap_three_easy {b : ℕ} (hb : 7≤b) :
    EasyWidth 7 b 3 (expected 7 b (b+3)) := by
  let e := 7+(b-7)%2
  let k := (b-7)/2
  have hbe : b=e+2*k := by dsimp [e,k]; omega
  have he : e=7 ∨ e=8 := by dsimp [e]; omega
  have hae : 7≤e := by dsimp [e]; omega
  obtain ⟨t,_,hr,hs⟩ := offset_rank (a:=7) (u:=3) (e:=e) (k:=k) (by decide) hae
  rw [hbe,hr,easy_tick (by decide : 0<7)]
  rcases he with h|h
  · rw [h] at hs ⊢
    have ht : 22≤t := by norm_num [slope,D] at hs; omega
    unfold EasyWidth
    omega
  · rw [h] at hs ⊢
    have ht : 25≤t := by norm_num [slope,D] at hs; omega
    unfold EasyWidth
    omega

#print axioms from_ready_easy_seeds
#print axioms seven_gap_three_easy
end RectangularH3.ShortPlateau
