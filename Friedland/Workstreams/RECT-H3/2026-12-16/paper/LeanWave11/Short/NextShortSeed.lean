import LastShortSeed

namespace RectangularH3.ShortPlateau

/-- From a current short-axis plateau, jump directly to the first tick
with any strictly smaller offset. The theorem does not assume that the
new offset decreases by exactly one. -/
theorem next_plateau {a e u t k : ℕ} (hu : u+2<a) (ht : 0<t)
    (hR : expected a (e+2*k) (e+2*k+u)=t+a*k)
    (hs : 0<slope a e u (t-1)) :
    let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u (t-1)).toNat
    k<j ∧
    (∀ n, k≤n → n<j → expected a (e+2*n) (e+2*n+u)=t+a*n) ∧
    expected a (e+2*j) (e+2*j+u)<t+a*j := by
  intro j
  have hj : k<j := by
    by_contra! H
    have H' := (tick_rank_iff hu hs).2 H
    rw [hR] at H'
    omega
  refine ⟨hj,?_,?_⟩
  · intro n hn hN
    have hG := rank_step_iter (e:=e+2*k) hu (n-k)
    have he : e+2*k+2*(n-k)=e+2*n := by omega
    rw [he,hR] at hG
    have hC : a*k+a*(n-k)=a*n := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hL : ¬ expected a (e+2*n) (e+2*n+u)≤(t-1)+a*n :=
      fun h => Nat.not_le_of_gt hN ((tick_rank_iff hu hs).1 h)
    omega
  · have hT := (tick_rank_iff (k:=j) hu hs).2 (show j≤j from le_rfl)
    omega

#print axioms next_plateau
end RectangularH3.ShortPlateau
