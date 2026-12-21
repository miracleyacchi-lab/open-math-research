import ThirdG8AffineStep2342

namespace RectangularH3.ThirdG9

def g8FirstFee0005 (k g : ℤ) : ℤ :=
  if g=0 then 2*k else if g=1 then k else 1

/-- Actual block path accounting after each earlier selected span's
cost has been redistributed to all its later labels. The tail rank
decreases by exactly the actual gain. A proof of this predicate must
use original guarded rank growth; the predicate is not a genericity
or dominance assumption. c is signed loss paid, w is half-edge count. -/
inductive G8RankRoute0005 : ℕ → ℤ → ℤ → ℤ → Prop
  | nil (k) : G8RankRoute0005 0 k 0 0
  | skip {n k c w} (h : G8RankRoute0005 n k c w) :
      G8RankRoute0005 (n+1) k (c+(if 0<k then 1 else 0)) w
  | take {n k c w} (g : ℤ) (hg : 0≤g ∧ g≤2 ∧ g≤k)
      (h : G8RankRoute0005 n (k-g) c w) :
      G8RankRoute0005 (n+1) k (c+g8FirstFee0005 k g+g*n) (w+n)

theorem g8_route_rank_bounds0005 {n : ℕ} {k c w : ℤ}
    (h : G8RankRoute0005 n k c w) :
    0 ≤ c ∧ 0 ≤ w ∧ (w : ℚ) ≤ g8TailWeight2342 n := by
  induction h with
  | nil k => simp [g8TailWeight2342]
  | @skip n k c w h ih =>
    obtain ⟨hc,hw,hW⟩ := ih
    refine ⟨?_,hw,?_⟩
    · split_ifs <;> omega
    · push_cast
      simp only [g8TailWeight2342] at *
      have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
      nlinarith
  | @take n k c w g hg h ih =>
    obtain ⟨hc,hw,hW⟩ := ih
    obtain ⟨hg₀,hg₂,hgk⟩ := hg
    refine ⟨?_,by omega,?_⟩
    · have hgn : 0≤g*(n:ℤ) := mul_nonneg hg₀ (Int.natCast_nonneg _)
      unfold g8FirstFee0005
      split_ifs <;> omega
    · push_cast
      simp only [g8TailWeight2342] at *
      nlinarith

/-- The actual G8 affine estimate for the redistributed rank route;
the θ≥0 hypothesis is used precisely at rank zero. -/
theorem g8_route_affine_bound0005 {n : ℕ} {k c w : ℤ}
    (h : G8RankRoute0005 n k c w) (θ : ℚ) (hθ : 0 ≤ θ) :
    g8MinCost2342 n k θ ≤ (c:ℚ)-θ*w := by
  induction h with
  | nil k =>
    simp only [Nat.cast_zero,Int.cast_zero,mul_zero,sub_zero]
    by_cases hk : 0 < k
    · exact (if_pos hk).trans_le (min_le_left _ _)
    · simp [g8MinCost2342,hk,g8TailWeight2342]
  | @skip n k c w h ih =>
    by_cases hk : 0 < k
    · cases n with
      | zero =>
        have hcc := (g8_route_rank_bounds0005 h).1
        have hW := (g8_route_rank_bounds0005 h).2
        have hw : w=0 := by
          simp [g8TailWeight2342] at hW
          exact le_antisymm hW.2 hW.1
        rw [hw,if_pos hk]
        have h0 : g8MinCost2342 1 k θ ≤ 1 := by
          simp only [g8MinCost2342,if_pos hk,Int.cast_one]
          exact min_le_left _ _
        push_cast
        simp only [Int.cast_zero,mul_zero,sub_zero]
        exact h0.trans (by exact_mod_cast (show 1 ≤ c+1 by omega))
      | succ n =>
        have h₀ := g8_affine_isolated_step2342 ((n+1:ℕ)+1) k (by omega) (by omega) θ
        have h₁ : (((n+1:ℕ):ℤ)+1-1) = (n+1:ℕ) := by omega
        rw [Nat.cast_add,Nat.cast_one] at h₀
        change g8MinCost2342 (((n+1:ℕ):ℤ)+1) k θ ≤ 1 + g8MinCost2342 (((n+1:ℕ):ℤ)+1-1) k θ at h₀
        rw [h₁] at h₀
        push_cast
        rw [if_pos hk,Int.cast_add,Int.cast_one]
        linarith
    · rw [if_neg hk]
      have hr := g8_route_rank_bounds0005 (G8RankRoute0005.skip h)
      simp only [g8MinCost2342,if_neg hk]
      rw [add_zero]
      have hmul := mul_le_mul_of_nonneg_left hr.2.2 hθ
      have hc0 : (0:ℚ) ≤ (c:ℚ) := by exact_mod_cast (g8_route_rank_bounds0005 h).1
      linarith
  | @take n k c w g hg h ih =>
    by_cases hk : 0 < k
    · cases n with
      | zero =>
        have hcc := (g8_route_rank_bounds0005 h).1
        have hW := (g8_route_rank_bounds0005 h).2
        have hw : w=0 := by
          simp [g8TailWeight2342] at hW
          exact le_antisymm hW.2 hW.1
        have hFee : 1 ≤ g8FirstFee0005 k g := by
          unfold g8FirstFee0005
          split_ifs <;> omega
        have h0 : g8MinCost2342 1 k θ ≤ 1 := by
          simp only [g8MinCost2342,if_pos hk,Int.cast_one]
          exact min_le_left _ _
        simp [hw]
        exact h0.trans (by exact_mod_cast (show 1 ≤ c + g8FirstFee0005 k g by omega))
      | succ n =>
        let m : ℤ := ((n+1:ℕ):ℤ)+1
        have hm : 2 ≤ m := by dsimp [m]; omega
        have hM : m-1=((n+1:ℕ):ℤ) := by dsimp [m]; omega
        obtain ⟨hC₀,hC₁,hC₂⟩ := g8_complete_tail_2342 (m-1) k (by omega) (by omega)
        obtain ⟨hE₀,hE₁,hE₂⟩ := g8_single_star_empty_tail2342 m k hm (by omega)
        have he : (m-1)+1=m := by ring
        rw [he] at hC₀ hC₁ hC₂
        have hC : g8RectangleCost2342 m k ≤
          g8FirstFee0005 k g + g*(m-1) + g8RectangleCost2342 (m-1) (k-g) := by
          by_cases h0 : g=0
          · simpa [h0,g8FirstFee0005] using hC₀
          by_cases h1 : g=1
          · simpa [h1,h0,g8FirstFee0005] using hC₁
          have h2 : g=2 := by omega
          simpa [h2,g8FirstFee0005] using hC₂ (by omega)
        have hE : 2*(g8RectangleCost2342 m k-m) ≤
          m*(g8FirstFee0005 k g+g*(m-1)+g8EmptyTail2342 (m-1) (k-g)-m) := by
          by_cases h0 : g=0
          · simpa [h0,g8FirstFee0005] using hE₀
          by_cases h1 : g=1
          · simpa [h1,h0,g8FirstFee0005] using hE₁
          have h2 : g=2 := by omega
          simpa [h2,g8FirstFee0005] using hE₂ (by omega)
        have hn := g8_affine_selected_step2342 m k g (g8FirstFee0005 k g) hm (by omega)
          hg.2.2 θ hC hE
        rw [hM] at hn
        change g8MinCost2342 m k θ ≤ _
        apply hn.trans
        push_cast
        linarith
    · have hg0 : g=0 := by omega
      subst g
      have hk0 : k=0 := by omega
      subst k
      have hr := g8_route_rank_bounds0005 (G8RankRoute0005.take 0 hg h)
      have ha := mul_le_mul_of_nonneg_left hr.2.2 hθ
      have hc0 : (0:ℚ) ≤ (c+g8FirstFee0005 0 0+0*(n:ℤ):ℤ) := by exact_mod_cast hr.1
      simp only [g8MinCost2342,lt_irrefl,if_false]
      linarith

#print axioms g8_route_rank_bounds0005
#print axioms g8_route_affine_bound0005
end RectangularH3.ThirdG9
