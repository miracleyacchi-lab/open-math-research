import ShortDirectSeeds

/-! A relative-rank plateau cannot acquire a new hard row: the easy
test depends only on the offset, not on the current width within it. -/
namespace RectangularH3.ShortPlateau

def EasyWidth (a b u r : ℕ) : Prop := 2*b+u ≤ 2*(2*r/a)+(a-2)

theorem easy_tick {a u e t k : ℕ} (ha : 0 < a) :
    EasyWidth a (e+2*k) u (t+a*k) ↔ EasyWidth a e u t := by
  have he : 2*(t+a*k)=2*t+a*(2*k) := by ring
  unfold EasyWidth
  rw [he,Nat.add_mul_div_left _ _ ha]
  omega

/-- Starting from one proved easy point in any critical plateau,
all larger widths on that plateau follow without further calculations. -/
theorem from_easy_seed {a u e t j k : ℕ} (ha : 2 ≤ a) (hu : u+2<a)
    (hj : j≤k) (hr : ∀ m, j≤m → m≤k →
      expected a (e+2*m) (e+2*m+u) = t+a*m)
    (heasy : EasyWidth a (e+2*k) u (t+a*k))
    (seed : SpanAt a (e+2*j) (e+2*j+u))
    (lift : ∀ {b c r : ℕ}, b≤c → c-b≤a-2 → b+c≤2*(2*r/a)+(a-2) →
      ComplexSpan a b c r → ComplexSpan a (b+2) (c+2) (r+a)) :
    SpanAt a (e+2*k) (e+2*k+u) := by
  have he := (easy_tick (by omega)).mp heasy
  have H (n : ℕ) (hn : j+n≤k) : SpanAt a (e+2*(j+n)) (e+2*(j+n)+u) := by
    induction n with
    | zero => simpa using seed
    | succ n ih =>
      have hn' : j+n ≤ k := by omega
      have h₀ := hr (j+n) (by omega) hn'
      have h₁ := hr (j+(n+1)) (by omega) hn
      have H₀ := ih hn'
      unfold SpanAt at H₀ ⊢
      rw [h₀] at H₀
      rw [h₁]
      have HB : e+2*(j+(n+1))=e+2*(j+n)+2 := by omega
      rw [HB, show e+2*(j+n)+2+u=(e+2*(j+n)+u)+2 by omega,
        show t+a*(j+(n+1))=t+a*(j+n)+a by ring]
      have he' := (easy_tick (e:=e) (k:=j+n) (by omega)).mpr he
      exact lift (by omega) (by omega) (by unfold EasyWidth at he'; omega) H₀
  simpa only [Nat.add_sub_of_le hj] using H (k-j) (by omega)

#print axioms easy_tick
#print axioms from_easy_seed
end RectangularH3.ShortPlateau
