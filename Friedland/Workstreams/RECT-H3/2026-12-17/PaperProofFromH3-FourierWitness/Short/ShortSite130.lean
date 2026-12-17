import FourierShortPivot129

/-!
The two literal short-width column sites. The proof uses the actual
projected ordinary marks and one common main residual; it never uses a
test virtual column as an actual direction.
-/
namespace RectangularH3.FortyEight.FourierShort
open scoped BigOperators
noncomputable section

variable {K H I : Type*} [Field K] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

def siteQ (u lam : K) (alpha : H → I → K) (own : Option (H × I)) :
    (V4 K × (H → K)) →ₗ[K] V2 K × (H → K) :=
  match own with
  | none => noOwnQ u lam
  | some (h,i) => ownQ u lam (alpha h i) h

omit [Fintype H] [Fintype I] [DecidableEq I] in
theorem siteQ_main (u lam : K) (alpha : H → I → K) (own : Option (H × I))
    (x : V4 K × (H → K)) :
    (siteQ u lam alpha own x).1 = twoLin u lam x.1 := by
  cases own with
  | none => rfl
  | some p => obtain ⟨h,i⟩ := p; rfl

/-- Evaluate the exact coordinate-code ordinary sum and a single physical
    main residual in this site. Ordinary code i has no coordinates other
    than i, so evaluating at i leaves exactly one term per group. -/
def siteSum (u lam dummy : K) (alpha : H → I → K)
    (own : Option (H × I)) (coeff : H → I → K) (rest : I → V4 K)
    (i : I) : V2 K × (H → K) :=
  (∑ h, coeff h i • siteQ u lam alpha own (ordMark h (alpha h i) dummy)) +
    siteQ u lam alpha own (rest i, 0)

omit [Fintype I] [DecidableEq I] in
private theorem none_ordinary_projection (u lam dummy : K) (alpha : H → I → K)
    (coeff : H → I → K) (rest : I → V4 K)
    (i : I) (h : H) :
    (siteSum u lam dummy alpha none coeff rest i).2 h = coeff h i := by
  let L : (V2 K × (H → K)) →ₗ[K] K :=
    (LinearMap.proj (R := K) (φ := fun _ : H => K) h).comp (LinearMap.snd K _ _)
  change L (siteSum u lam dummy alpha none coeff rest i) = _
  unfold siteSum
  simp only [map_add,map_sum,map_smul,siteQ,noOwnQ_ordinary]
  change (∑ k, coeff k i • Pi.single (M := fun _ : H => K) k 1 h) + 0 = coeff h i
  rw [add_zero, Fintype.sum_eq_single h]
  · simp
  · intro k hk
    simp [Ne.symm hk]

omit [Fintype I] [DecidableEq I] in
theorem ordinary_coefficients_none (u lam dummy : K) (alpha : H → I → K)
    (coeff : H → I → K) (rest : I → V4 K)
    (hzero : ∀ i, siteSum u lam dummy alpha none coeff rest i = 0) :
    coeff = 0 := by
  funext h i
  rw [← none_ordinary_projection u lam dummy alpha coeff rest i h, hzero]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- This is the essential short-width projection. With no ordinary owner,
    the ordinary coordinate identities kill the ordinary coefficients
    before projecting to the two conic rows. With an ordinary owner, all
    projected ordinary marks already have zero main coordinates, because
    the roster puts the common dummy in that column. -/
theorem main_zero_of_projected_sum (u lam dummy : K) (alpha : H → I → K)
    (own : Option (H × I)) (coeff : H → I → K) (rest : I → V4 K)
    (hdummy : ∀ h i, own = some (h,i) → lam = dummy)
    (hzero : ∀ i, siteSum u lam dummy alpha own coeff rest i = 0) :
    ∀ i, twoLin u lam (rest i) = 0 := by
  cases own with
  | none =>
    have hc := ordinary_coefficients_none u lam dummy alpha coeff rest hzero
    intro i
    have hp := congrArg Prod.fst (hzero i)
    simpa [siteSum, hc, siteQ_main] using hp
  | some p =>
    obtain ⟨h₀,i₀⟩ := p
    have he := hdummy h₀ i₀ rfl
    subst dummy
    intro i
    let L : (V2 K × (H → K)) →ₗ[K] V2 K := LinearMap.fst K _ _
    have hp := congrArg L (hzero i)
    simp only [siteSum, map_add, map_sum, map_smul, map_zero] at hp
    change (∑ h, coeff h i • (siteQ u lam alpha (some (h₀,i₀)) (ordMark h (alpha h i) lam)).1) +
      (siteQ u lam alpha (some (h₀,i₀)) (rest i,0)).1 = 0 at hp
    simpa [siteQ_main, ordMark, two_B_owner] using hp

/-- At an ordinary owner site the genuinely omitted coefficient is zero.
    Thus the virtual pivot may be used for testing coefficient vanishing
    without changing the genuine equation. -/
theorem ordinary_coefficients_owner (u lam : K) (alpha : H → I → K)
    (h₀ : H) (i₀ : I) (coeff : H → I → K)
    (hinj : Function.Injective (alpha h₀)) (hmask : coeff h₀ i₀ = 0)
    (hzero : ∀ i, siteSum u lam lam alpha (some (h₀,i₀)) coeff 0 i = 0) :
    coeff = 0 := by
  have hsyn : ownerSynthesis u lam alpha h₀ i₀ coeff = 0 := by
    funext h i
    rw [ownerSynthesis_code]
    have hEq (l : H) :
        coeff l i * ownerOrd u lam alpha h₀ i₀ l i h =
        coeff l i * (ownQ u lam (alpha h₀ i₀) h₀ (ordMark l (alpha l i) lam)).2 h := by
      by_cases hh : l = h₀ ∧ i = i₀
      · obtain ⟨rfl,rfl⟩ := hh
        simp [hmask]
      · simp [ownerOrd, hh]
    simp_rw [hEq]
    let L : (V2 K × (H → K)) →ₗ[K] K :=
      (LinearMap.proj (R := K) (φ := fun _ : H => K) h).comp (LinearMap.snd K _ _)
    have hp := congrArg L (hzero i)
    simp only [siteSum, map_add, map_sum, map_smul, map_zero] at hp
    change (∑ l, coeff l i * (ownQ u lam (alpha h₀ i₀) h₀ (ordMark l (alpha l i) lam)).2 h) +
      (ownQ u lam (alpha h₀ i₀) h₀ (0 : V4 K × (H → K))).2 h = 0 at hp
    rw [map_zero] at hp
    simpa using hp
  have h0 : ownerSynthesis u lam alpha h₀ i₀ 0 = 0 := by
    funext h i
    simp [ownerSynthesis]
  exact (ownerSynthesis_bijective u lam alpha h₀ i₀ hinj).1 (hsyn.trans h0.symm)

#print axioms ordinary_coefficients_none
#print axioms main_zero_of_projected_sum
#print axioms ordinary_coefficients_owner
end
end RectangularH3.FortyEight.FourierShort
