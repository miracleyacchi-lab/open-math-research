import FortyEightTstar133

/-! Pass from conditional distinct-tuple averages to the actual uniform
all-tuples mean and to the mixed scalar exit in FORTYEIGHT §3. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def distinctProbability133 (K : Type*) [Field K] (n b : ℕ) : K :=
  ((b.descFactorial n : ℕ) : K)/(b : K)^n

def allOwnerMean133 {n b : ℕ} (f : (Fin n → Fin b) → K) : K :=
  (∑ j, f j)/(b : K)^n

/-- The conditioned distribution is the restriction of the uniform
all-word distribution to precisely the injective words. Repeats are
discarded using only nonnegative rank on those words. -/
theorem owner_sample_contribution133 {n b : ℕ} (hb : 0 < b) (hnb : n ≤ b)
    (f : (Fin n → Fin b) → K) (h0 : ∀ x, 0 ≤ f x) :
    distinctProbability133 K n b * ownerSampleMean133 (fun e => f e) ≤ allOwnerMean133 f := by
  let inc : OrderedOwners133 n b ↪ (Fin n → Fin b) :=
    ⟨fun e => e, fun x y h => Function.Embedding.ext (congrFun h)⟩
  have hsum : (∑ e : OrderedOwners133 n b, f e) ≤ ∑ j, f j := by
    calc
      _ = ∑ j ∈ Finset.univ.map inc, f j := (Finset.sum_map _ _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => h0 x)
  have hc : (Fintype.card (OrderedOwners133 n b) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sample_count_pos133 hnb).ne'
  have hp : 0 < (b : K)^n := pow_pos (Nat.cast_pos.mpr hb) _
  have he : distinctProbability133 K n b * ownerSampleMean133 (fun e => f e) =
      (∑ e : OrderedOwners133 n b, f e)/(b : K)^n := by
    unfold distinctProbability133 ownerSampleMean133
    rw [← ordered_owner_card133]
    field_simp [hc,hp.ne']
  rw [he]
  exact div_le_div_of_nonneg_right hsum hp.le

/-- Iterated unrestricted rank averaging supplies the d^n v upper
bound. The result charges the exact distinct-tuple probability. -/
theorem mixed_growth_comparison133 {n b : ℕ} (hb : 0 < b) (hnb : n ≤ b)
    (f : (Fin n → Fin b) → K) (h0 : ∀ x, 0 ≤ f x)
    {d v rho T Cost : K}
    (hT : T*(v/rho)-Cost ≤ ownerSampleMean133 (fun e => f e))
    (hIter : allOwnerMean133 f ≤ d^n*v) :
    distinctProbability133 K n b*(T*(v/rho)-Cost) ≤ d^n*v := by
  have hp : 0 ≤ distinctProbability133 K n b :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  exact (mul_le_mul_of_nonneg_left hT hp).trans
    ((owner_sample_contribution133 hb hnb f h0).trans hIter)

/-- The exact final displayed inequality of §3, conditional only on
the earlier genuine iteration and minimizer inequalities. The proof
does not require v>0. -/
theorem mixed_exit_inequality133 {n : ℕ} {d v rho T Cost P b pi : K}
    (hd : 0 < d) (hrho : 0 < rho) (hGap : d^n*rho < pi*T)
    (hIter : pi*(T*(v/rho)-Cost) ≤ d^n*v)
    (hMin : d*(rho-v) ≤ P/b) :
    d*(1-(pi*Cost)/(pi*T-d^n*rho)) ≤ P/(b*rho) := by
  let g := pi*T-d^n*rho
  have hg : 0 < g := sub_pos.mpr hGap
  have hv : (v/rho)*g ≤ pi*Cost := by
    have he : (v/rho)*g + d^n*v = pi*(T*(v/rho)-Cost) + pi*Cost := by
      dsimp only [g]
      field_simp [hrho.ne']
      ring
    linarith
  have hv' := (le_div_iff₀ hg).mpr hv
  calc
    _ ≤ d*(1-v/rho) := mul_le_mul_of_nonneg_left (sub_le_sub_left hv' 1) hd.le
    _ = (d*(rho-v))/rho := by field_simp [hrho.ne']
    _ ≤ (P/b)/rho := div_le_div_of_nonneg_right hMin hrho.le
    _ = _ := div_div ..

/-- The exact interface from the verified T* conditional lower
bound and the genuine all-tuple iteration to the paper's final exit. -/
theorem fortyEight_sample_exit133 {n b : ℕ}
    (hb : 0 < b) (hnb : n ≤ b)
    (f : (Fin n → Fin b) → K) (h0 : ∀ x, 0 ≤ f x)
    {d v rho T Cost P : K} (hd : 0 < d) (hrho : 0 < rho)
    (hGap : d^n*rho < distinctProbability133 K n b*T)
    (hT : T*(v/rho)-Cost ≤ ownerSampleMean133 (fun e => f e))
    (hIter : allOwnerMean133 f ≤ d^n*v)
    (hMin : d*(rho-v) ≤ P/(b : K)) :
    d*(1-(distinctProbability133 K n b*Cost)/
        (distinctProbability133 K n b*T-d^n*rho)) ≤ P/((b : K)*rho) :=
  mixed_exit_inequality133 hd hrho hGap
    (mixed_growth_comparison133 hb hnb f h0 hT hIter) hMin

#print axioms owner_sample_contribution133
#print axioms mixed_growth_comparison133
#print axioms mixed_exit_inequality133
#print axioms fortyEight_sample_exit133
end
end RectangularH3.FortyEight
