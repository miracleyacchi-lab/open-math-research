import ResearchVerification.Friedland.RectH2.PoleQuartic
import ResearchVerification.Friedland.RectH2.GenericRankOpen
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Perfect

/-! Canonical unbalanced-chain-complete-h2-paper/PROOF.md §5:
a nonzero rank minor persists as the coalesced low nodes separate
to finite distinct nodes. Here the floor-zero right coefficient
formula is literal. The selected unowned-node perturbation and
identification of this formula with the original evaluation inverse
are separate obligations; this is not the complete unbalanced gate. -/
namespace ResearchVerification.Friedland.RectH2.PoleFinitePerturbation

open Matrix Module Filter
open scoped BigOperators Topology

section Rank
variable {I J : Type} [Fintype I] [Fintype J]

/-- Fix the compression and right inverse at the original witness.
Their determinant is nonzero at zero and remains nonzero nearby.
No choice of a new compression at every parameter is used. -/
theorem rank_persists (A : ℂ → Matrix I J ℂ)
    (hc : ContinuousAt A 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), (A 0).rank ≤ (A t).rank := by
  classical
  obtain ⟨B,hB⟩ := GenericRankOpen.rank_compression (A 0)
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hB
  have hm : ContinuousAt (fun t : ℂ => B*A t*C) 0 :=
    (continuousAt_const.mul hc).mul continuousAt_const
  have hd : ContinuousAt (fun t : ℂ => (B*A t*C).det) 0 :=
    (continuous_id.matrix_det.continuousAt).comp 0 hm
  have hd0 : (B*A 0*C).det ≠ 0 := by
    rw [hC,Matrix.det_one]
    exact one_ne_zero
  filter_upwards [hd.eventually_ne hd0] with t ht
  have hs : Function.Surjective (B*A t*C).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
  have hsur : Function.Surjective (B*A t).mulVec := by
    intro y
    obtain ⟨v,hv⟩ := hs y
    exact ⟨C.mulVec v,(Matrix.mulVec_mulVec _ _ _).trans hv⟩
  have hr : (B*A t).rank=(A 0).rank := by
    change finrank ℂ (LinearMap.range (B*A t).mulVecLin)=_
    rw [LinearMap.range_eq_top.mpr hsur,finrank_top]
    simp
  rw [← hr]
  exact Matrix.rank_mul_le_right B (A t)

/-- All finite regularity conditions hold together with the original
rank lower bound at a genuinely nonzero finite parameter. -/
theorem exists_nonzero_rank (A : ℂ → Matrix I J ℂ)
    (hc : ContinuousAt A 0) {P : ℂ → Prop}
    (hP : ∀ᶠ t in 𝓝 (0 : ℂ), P t) :
    ∃ t : ℂ, t ≠ 0 ∧ P t ∧ (A 0).rank ≤ (A t).rank := by
  have hgood : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      P t ∧ (A 0).rank ≤ (A t).rank :=
    (hP.and (rank_persists A hc)).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 :=
    self_mem_nhdsWithin
  obtain ⟨t,ht,hr⟩ := (hne.and hgood).exists
  exact ⟨t,ht,hr⟩

end Rank

section Pole
variable {B L A G P : Type} [Fintype B] [Fintype L] [Fintype A]
  [Fintype G] [Fintype P]

/-- The actual floor-zero right moment coefficient, before any
normalization or substitution of abstract independent entries. -/
noncomputable def rightValue (f : B → Polynomial ℂ) (lam : P → ℂ)
    (beta : B → L → ℂ) (z : L → ℂ) (i : P) (b : B) (l : L) : ℂ :=
  beta b l*lam i*(f b).eval (z l)/((z l-lam i)*(f b).eval (lam i))

/-- Literal matrix of the projected Kronecker sum. The left matrices
are fixed here at the prescribed abstract witness, exactly as in the
right rank-open argument of the original proof. -/
noncomputable def repairMatrix (M : P → G → A → ℂ)
    (f : B → Polynomial ℂ) (lam : P → ℂ) (beta : B → L → ℂ)
    (z : L → ℂ) : Matrix (G × B) (A × L) ℂ :=
  fun q p => ∑ i : P,M i q.1 p.1*rightValue f lam beta z i q.2 p.2

/-- Straight-line separation of the low nodes. The rank-open
argument uses the same high polynomials and fixed beta coefficients
throughout the perturbation. -/
theorem separated_right_rank (M : P → G → A → ℂ)
    (f : B → Polynomial ℂ) (lam : P → ℂ) (beta : B → L → ℂ)
    (z0 : ℂ) (hz0 : z0 ≠ 0)
    (hzlam : ∀ i,z0 ≠ lam i)
    (hflam : ∀ b i,(f b).eval (lam i) ≠ 0)
    (hf0 : ∀ b,(f b).eval z0 ≠ 0)
    (slope : L → ℂ) (hslope : Function.Injective slope) :
    ∃ z : L → ℂ, Function.Injective z ∧
      (∀ l,z l ≠ 0) ∧ (∀ l i,z l ≠ lam i) ∧
      (∀ b l,(f b).eval (z l) ≠ 0) ∧
      (repairMatrix M f lam beta (fun _ => z0)).rank ≤
        (repairMatrix M f lam beta z).rank := by
  classical
  let z (t : ℂ) (l : L) := z0+t*slope l
  have hz (l : L) : Continuous (fun t => z t l) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hzbase (l : L) : z 0 l=z0 := by simp [z]
  have hright (i : P) (b : B) (l : L) :
      ContinuousAt (fun t => rightValue f lam beta (z t) i b l) 0 := by
    unfold rightValue
    have hnum : Continuous (fun t : ℂ => beta b l*lam i*(f b).eval (z t l)) :=
      continuous_const.mul ((f b).continuous.comp (hz l))
    have hden : Continuous (fun t : ℂ => (z t l-lam i)*(f b).eval (lam i)) :=
      ((hz l).sub continuous_const).mul continuous_const
    exact hnum.continuousAt.div hden.continuousAt
      (by rw [hzbase]; exact mul_ne_zero (sub_ne_zero.mpr (hzlam i)) (hflam b i))
  let N (t : ℂ) := repairMatrix M f lam beta (z t)
  have hN : ContinuousAt N 0 := by
    apply continuousAt_pi.mpr
    intro q
    apply continuousAt_pi.mpr
    intro p
    change ContinuousAt (fun t : ℂ => ∑ i : P,
      M i q.1 p.1*rightValue f lam beta (z t) i q.2 p.2) 0
    apply continuousAt_finsetSum
    intro i _
    exact continuousAt_const.mul (hright i q.2 p.2)
  have hreg1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ l,z t l ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro l
    exact (hz l).continuousAt.eventually_ne (by rw [hzbase]; exact hz0)
  have hreg2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ l i,z t l ≠ lam i := by
    apply Filter.eventually_all.mpr
    intro l
    apply Filter.eventually_all.mpr
    intro i
    exact (hz l).continuousAt.eventually_ne (by rw [hzbase]; exact hzlam i)
  have hreg3 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ b l,(f b).eval (z t l) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro b
    apply Filter.eventually_all.mpr
    intro l
    exact ((f b).continuous.comp (hz l)).continuousAt.eventually_ne
      (by rw [hzbase]; exact hf0 b)
  have hreg : ∀ᶠ t in 𝓝 (0 : ℂ),
      (∀ l,z t l ≠ 0) ∧ (∀ l i,z t l ≠ lam i) ∧
        (∀ b l,(f b).eval (z t l) ≠ 0) :=
    hreg1.and (hreg2.and hreg3)
  obtain ⟨t,ht,⟨h1,h2,h3⟩,hRank⟩ := exists_nonzero_rank N hN hreg
  have h0 : N 0=repairMatrix M f lam beta (fun _ => z0) := by
    have he : z 0=(fun _ => z0) := funext hzbase
    simp only [N,he]
  rw [h0] at hRank
  refine ⟨z t,?_,h1,h2,h3,hRank⟩
  intro l k he
  apply hslope
  have hmul : t*slope l=t*slope k := add_left_cancel he
  exact mul_left_cancel₀ ht hmul

end Pole

#print axioms rank_persists
#print axioms exists_nonzero_rank
#print axioms separated_right_rank
end ResearchVerification.Friedland.RectH2.PoleFinitePerturbation
