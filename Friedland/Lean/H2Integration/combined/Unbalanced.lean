import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.Fin
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Floor.Div

/-! Two-Fourier cyclic band theorem. Friedland rectangle H2, polynomial rank subproblem.
Based on two-fourier-cyclic-band-repair.md, §§1–3, Dec 12 2026, and the original
ResearchVerification.Friedland.RectH2.Fourier* minor and ordering lemmas.
Also covers the structured pencil, long and short equations and the arithmetic
of two blocks from unbalanced-chain-complete-h2-paper.md §§2.1–4.3 and §6. This includes finite perturbation and the HIGH and LOW anti-diagonal coefficient identities. -/

section
/- FourierMatching -/

/-!
Balanced cyclic bands for the two-Fourier specialization, §3.
The explicit choice below proves the matching directly, including arbitrary
integer phase h. It also avoids any assumption of independent edge weights.
-/
namespace ResearchVerification.Friedland.RectH2.FourierMatching

def hit (A u x : ℤ) : Prop := x*u/A < (x+1)*u/A

def count (B C h y : ℤ) := (y+h+1)*C/B
def event (B C h y : ℤ) := count B C h y * B - h*C
def label (A u B C h y : ℤ) :=
  (event B C h y * u + C * (Int.gcd A u : ℤ) - 1) / (C*A)
def pick (A u B C h y : ℤ) := (label A u B C h y * A - 1) / u

variable {A u B C h y z L m : ℤ}

private theorem window (hB : 0 < B) (hy : hit B C (y+h)) :
    y*C < event B C h y ∧ event B C h y ≤ (y+1)*C := by
  have h1 := (Int.ediv_lt_iff_lt_mul hB).mp hy
  have h2 := Int.ediv_mul_le ((y+h+1)*C) hB.ne'
  unfold event count
  constructor <;> linarith only [h1,h2]

private theorem pos_hit (hA : 0 < A) (hu : 0 < u) (n : ℤ) :
    hit A u ((n*A-1)/u) := by
  let x := (n*A-1)/u
  have h1 : x*u ≤ n*A-1 := Int.ediv_mul_le _ hu.ne'
  have h2 : n*A-1 < (x+1)*u :=
    (Int.ediv_lt_iff_lt_mul hu).mp (show x < x+1 by omega)
  exact lt_of_lt_of_le ((Int.ediv_lt_iff_lt_mul hA).mpr (show x*u < n*A by omega))
    ((Int.le_ediv_iff_mul_le hA).mpr (show n*A ≤ (x+1)*u by omega))

theorem within (hA : 0 < A) (hu : 0 < u) (hB : 0 < B) (hC : 0 < C)
    (hm : A - (Int.gcd A u : ℤ) ≤ m*u) (hy : hit B C (y+h)) :
    hit A u (pick A u B C h y) ∧ y-m ≤ pick A u B C h y ∧ pick A u B C h y ≤ y := by
  let g : ℤ := Int.gcd A u
  let n := label A u B C h y
  let e := event B C h y
  have hh : 0 < C*A := mul_pos hC hA
  have h1 : n*(C*A) ≤ e*u + C*g - 1 := Int.ediv_mul_le _ hh.ne'
  have h2 : e*u + C*g - 1 < (n+1)*(C*A) :=
    (Int.ediv_lt_iff_lt_mul hh).mp (show n < n+1 by omega)
  obtain ⟨hl,hr⟩ := window hB hy
  change y*C < e at hl
  change e ≤ (y+1)*C at hr
  change A-g ≤ m*u at hm
  have lo : (y-m)*u < n*A := by
    by_contra! no
    have h3 := mul_lt_mul_of_pos_right hl hu
    have h4 := mul_le_mul_of_nonneg_left hm hC.le
    have h5 := mul_le_mul_of_nonneg_left no hC.le
    have h6 : e*u + C*g ≤ (n+1)*(C*A) := by omega
    linarith only [h3,h4,h5,h6]
  have hi : n*A ≤ (y+1)*u := by
    by_contra! no
    have hgA : g ∣ A := Int.gcd_dvd_left _ _
    have hgu : g ∣ u := Int.gcd_dvd_right _ _
    have hd : g ∣ n*A-(y+1)*u :=
      Int.dvd_sub (Int.dvd_mul_of_dvd_right hgA) (Int.dvd_mul_of_dvd_right hgu)
    have h3 := mul_le_mul_of_nonneg_left (Int.le_of_dvd (sub_pos.mpr no) hd) hC.le
    have h4 := mul_le_mul_of_nonneg_right hr hu.le
    linarith only [h1,h3,h4]
  refine ⟨pos_hit hA hu n,(Int.le_ediv_iff_mul_le hu).mpr ?_,?_⟩
  · change (y-m)*u ≤ n*A-1
    omega
  · have he : (n*A-1)/u < y+1 := (Int.ediv_lt_iff_lt_mul hu).mpr (by omega)
    change (n*A-1)/u ≤ y
    omega

theorem increasing (hA : 0 < A) (hu : 0 < u) (hB : 0 < B) (hC : 0 < C)
    (huA : u ≤ A) (hd : C*A ≤ B*u) (hyz : y < z) (hz : hit B C (z+h)) :
    pick A u B C h y < pick A u B C h z := by
  have h1 : count B C h y < count B C h z :=
    lt_of_le_of_lt (Int.ediv_le_ediv hB (mul_le_mul_of_nonneg_right
      (show y+h+1 ≤ z+h by omega) hC.le)) hz
  have h2 := mul_le_mul_of_nonneg_right
    (show count B C h y+1 ≤ count B C h z by omega) hB.le
  have h3 : event B C h y + B ≤ event B C h z := by unfold event; linarith only [h2]
  have h4 := mul_le_mul_of_nonneg_right h3 hu.le
  have hh := mul_pos hC hA
  have h5 : label A u B C h y + 1 ≤ label A u B C h z := by
    apply (Int.le_ediv_iff_mul_le hh).mpr
    unfold label
    linarith only [Int.ediv_mul_le
      (event B C h y*u + C*(Int.gcd A u : ℤ)-1) hh.ne',hd,h4]
  have h6 := mul_le_mul_of_nonneg_right h5 hA.le
  have h7 := Int.ediv_mul_le (label A u B C h y*A-1) hu.ne'
  suffices pick A u B C h y + 1 ≤ pick A u B C h z by omega
  apply (Int.le_ediv_iff_mul_le hu).mpr
  unfold pick
  linarith only [h6,h7,huA]


theorem hit_add (hB : 0 < B) (hL : B ∣ L) (hz : hit B C z) :
    hit B C (z+L) := by
  obtain ⟨t,rfl⟩ := hL
  unfold hit at *
  rw [show (z+B*t)*C=z*C+(t*C)*B by ring,show (z+B*t+1)*C=(z+1)*C+(t*C)*B by ring,
      Int.add_mul_ediv_right _ _ hB.ne',Int.add_mul_ediv_right _ _ hB.ne']
  omega

theorem periodic (hA : 0 < A) (hu : 0 < u) (hB : 0 < B) (hC : 0 < C)
    (ha : A ∣ L) (hb : B ∣ L) :
    pick A u B C h (y+L) = pick A u B C h y + L := by
  have ev : event B C h (y+L) = event B C h y + L*C := by
    obtain ⟨t,rfl⟩ := hb
    unfold event count
    rw [show (y+B*t+h+1)*C=(y+h+1)*C+(t*C)*B by ring,Int.add_mul_ediv_right _ _ hB.ne']
    ring
  obtain ⟨s,rfl⟩ := ha
  have el : label A u B C h (y+A*s)=label A u B C h y+s*u := by
    unfold label
    rw [ev,show (event B C h y + A*s*C)*u + C*(Int.gcd A u : ℤ) - 1 =
          event B C h y*u + C*(Int.gcd A u : ℤ) - 1 + (s*u)*(C*A) by ring,
        Int.add_mul_ediv_right _ _ (mul_pos hC hA).ne']
  unfold pick
  rw [el,show (label A u B C h y + s*u)*A-1=label A u B C h y*A-1+(A*s)*u by ring,
      Int.add_mul_ediv_right _ _ hu.ne']

/-- A complete matching for any chosen representatives in a period.
Every selected slot y is matched to a dense slot in [y-m,y].
Distinct selected slots in a period get distinct partners modulo L. -/
theorem cyclic_band (hA : 0 < A) (hu : 0 < u) (hB : 0 < B) (hC : 0 < C)
    (huA : u ≤ A) (hd : C*A ≤ B*u)
    (hm : A - (Int.gcd A u : ℤ) ≤ m*u)
    (_hL : 0 < L) (ha : A ∣ L) (hb : B ∣ L) (h : ℤ) :
    ∃ f : ℤ → ℤ,
      (∀ y, hit B C (y+h) → hit A u (f y) ∧ y-m ≤ f y ∧ f y ≤ y) ∧
      (∀ y, f (y+L) = f y+L) ∧
      ∀ y z, hit B C (y+h) → hit B C (z+h) → y < z → z < y+L →
        f y % L ≠ f z % L := by
  refine ⟨pick A u B C h,fun _ hy => within hA hu hB hC hm hy,
    fun _ => periodic hA hu hB hC ha hb,?_⟩
  intro y z hy hz hyz hzy he
  have hl := increasing hA hu hB hC huA hd hyz hz
  have hy' : hit B C (y+L+h) := by
    rw [add_right_comm]
    exact hit_add hB hb hy
  have hr := increasing hA hu hB hC huA hd hzy hy'
  rw [periodic hA hu hB hC ha hb] at hr
  have hm' : pick A u B C h y ≡ pick A u B C h z [ZMOD L] := he
  have hh := Int.le_of_dvd (sub_pos.mpr hl) hm'.dvd
  omega

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Band -/

section

/-! Canonical paper 2c864453 §2(a), pinned cdf0c916 §2.
Local arithmetic used by the finite cyclic-order argument.
The integer-indexed shift draft is preserved in the earlier archive. -/
namespace ResearchVerification.Friedland.RectH2.FourierUncrossing

/-- Two crossing lifted edges may be uncrossed without leaving the
original displacement interval. The total displacement is unchanged
and the squared displacement strictly decreases. -/
theorem uncross (x x' y y' m : ℤ)
    (hx : x < x') (hy : y' < y)
    (_h₁ : 0 ≤ y - x) (h₂ : y - x ≤ m)
    (h₃ : 0 ≤ y' - x') (_h₄ : y' - x' ≤ m) :
    (0 ≤ y' - x ∧ y' - x ≤ m) ∧
    (0 ≤ y - x' ∧ y - x' ≤ m) ∧
    (y' - x) + (y - x') = (y - x) + (y' - x') ∧
    (y' - x)^2 + (y - x')^2 < (y - x)^2 + (y' - x')^2 := by
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by ring, ?_⟩
  have hp : 0 < (x' - x) * (y - y') :=
    mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  nlinarith only [hp]

/-- Large linear weight encodes the original lexicographic cost,
when the squared costs lie in the prescribed finite bound. -/
theorem weighted_cost_lt (s s' q q' M V : ℤ)
    (hV : M < V) (hq : 0 ≤ q) (hqM : q ≤ M)
    (hq' : 0 ≤ q')
    (h : s < s' ∨ (s = s' ∧ q < q')) :
    V*s + q < V*s' + q' := by
  rcases h with hs | ⟨hs, hqq⟩
  · have hnon : 0 ≤ V := by omega
    have hdiff : 0 ≤ s' - s - 1 := by omega
    have hp : 0 ≤ V * (s' - s - 1) := mul_nonneg hnon hdiff
    nlinarith only [hp, hV, hqM, hq']
  · rw [hs]
    linarith only [hqq]

end ResearchVerification.Friedland.RectH2.FourierUncrossing
end

section

/-! cdf0c916 §2; 2c864453 §2(a). The final coefficient argument
for the shared-displacement cyclic Fourier minor. The unique minimum
must be supplied by the finite periodic uncrossing proof; it is not
asserted here for arbitrary matrices. Independent initial focused-check candidate. -/
namespace ResearchVerification.Friedland.RectH2.FourierMinor

open Polynomial
open scoped BigOperators

variable {I : Type*}

/-- Columns index inputs, rows index outputs. `d` is the lifted
nonnegative displacement of that edge. Forbidden edges are zero. -/
noncomputable def band (allowed : I → I → Prop) [DecidableRel allowed] (d : I → I → ℕ)
    (W : ℕ) : Matrix I I ℂ[X] :=
  fun i j => if allowed i j then X ^ (W * d i j + d i j ^ 2) else 0

variable [Fintype I]

def cost (d : I → I → ℕ) (W : ℕ) (s : Equiv.Perm I) : ℕ :=
  ∑ j : I, (W * d (s j) j + d (s j) j ^ 2)

/-- The unsigned Leibniz product is a single monomial on a permitted
matching and is zero on a forbidden one. -/
theorem matching_product (allowed : I → I → Prop) [DecidableRel allowed] (d : I → I → ℕ)
    (W : ℕ) (s : Equiv.Perm I) :
    (∏ j : I, band allowed d W (s j) j) =
      if (∀ j, allowed (s j) j) then X ^ cost d W s else 0 := by
  classical
  by_cases h : ∀ j, allowed (s j) j
  · rw [if_pos h]
    calc
      _ = ∏ j : I, (X : ℂ[X]) ^ (W * d (s j) j + d (s j) j ^ 2) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [band, if_pos (h j)]
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [band, if_neg hj]

variable [DecidableEq I]

/-- A uniquely cheapest permitted matching contributes its sign to
that exact coefficient of the determinant. Every other permutation
is either forbidden or contributes at strictly higher degree. -/
theorem coeff_det_of_unique_min (allowed : I → I → Prop) [DecidableRel allowed]
    (d : I → I → ℕ) (W : ℕ) (s₀ : Equiv.Perm I)
    (h₀ : ∀ j, allowed (s₀ j) j)
    (hmin : ∀ s : Equiv.Perm I, s ≠ s₀ →
      (∀ j, allowed (s j) j) → cost d W s₀ < cost d W s) :
    (band allowed d W).det.coeff (cost d W s₀) =
      ((Equiv.Perm.sign s₀ : ℤ) : ℂ) := by
  classical
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  have hterm (s : Equiv.Perm I) :
      (((Equiv.Perm.sign s : ℤ) : ℂ[X]) *
        ∏ j : I, band allowed d W (s j) j).coeff (cost d W s₀) =
      if (∀ j, allowed (s j) j) ∧ cost d W s₀ = cost d W s
      then ((Equiv.Perm.sign s : ℤ) : ℂ) else 0 := by
    have hc : ((Equiv.Perm.sign s : ℤ) : ℂ[X]) =
        C ((Equiv.Perm.sign s : ℤ) : ℂ) := by simp
    rw [hc, matching_product]
    by_cases hs : ∀ j, allowed (s j) j
    · rw [if_pos hs, Polynomial.coeff_C_mul_X_pow]
      simp [hs]
    · simp [hs]
  simp_rw [hterm]
  rw [Finset.sum_eq_single s₀]
  · simp [h₀]
  · intro s _ hs
    by_cases ha : ∀ j, allowed (s j) j
    · simp [ha, ne_of_lt (hmin s hs ha)]
    · simp [ha]
  · simp

/-- In particular the shared coefficient specialization has a
nonzero determinant polynomial. This does not assume independent
entries, only the matching uniqueness proved in the paper. -/
theorem det_ne_zero_of_unique_min (allowed : I → I → Prop) [DecidableRel allowed]
    (d : I → I → ℕ) (W : ℕ) (s₀ : Equiv.Perm I)
    (h₀ : ∀ j, allowed (s₀ j) j)
    (hmin : ∀ s : Equiv.Perm I, s ≠ s₀ →
      (∀ j, allowed (s j) j) → cost d W s₀ < cost d W s) :
    (band allowed d W).det ≠ 0 := by
  intro hz
  have h := coeff_det_of_unique_min allowed d W s₀ h₀ hmin
  rw [hz, Polynomial.coeff_zero] at h
  have hn : (Equiv.Perm.sign s₀ : ℤ) ≠ 0 := Units.ne_zero _
  exact (Int.cast_ne_zero.mpr hn : ((Equiv.Perm.sign s₀ : ℤ) : ℂ) ≠ 0) h.symm

end ResearchVerification.Friedland.RectH2.FourierMinor
end

section

/-! cdf0c916 §2: the finite-permutation part of the original periodic
uncrossing proof. The boundary shift δ is either 0 or L (or any multiple
of L). This draft still needs the ordered-list lift and determinant join. -/
namespace ResearchVerification.Friedland.RectH2.FourierCyclicSwap
open scoped BigOperators
open FourierUncrossing

variable {I : Type*}

def displacement (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) (i : I) : ℤ :=
  (b (s i) - a i) % L

def liftedOutput (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) (i : I) : ℤ :=
  a i + displacement L a b s i

def admissible (L m : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) : Prop :=
  ∀ i, displacement L a b s i ≤ m

private theorem lift_mod (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) (i : I) :
    liftedOutput L a b s i ≡ b (s i) [ZMOD L] := by
  unfold liftedOutput displacement
  have h := (Int.mod_modEq (b (s i) - a i) L).add_left (a i)
  rw [show a i + (b (s i) - a i) = b (s i) by ring] at h
  exact h

section
variable [DecidableEq I]

/-- Uniqueness of the canonical displacement after exchanging two lifted
outputs; the period correction is preserved even at the wrap boundary. -/
private theorem exchanged_displacement (L : ℤ) (a b : I → ℤ)
    (s : Equiv.Perm I) (i j : I) (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L])
    (h0 : 0 ≤ liftedOutput L a b s j + δ - a i)
    (h1 : liftedOutput L a b s j + δ - a i < L) :
    displacement L a b ((Equiv.swap i j).trans s) i =
      liftedOutput L a b s j + δ - a i := by
  have h := ((lift_mod L a b s j).add hδ).sub_right (a i)
  have hm : liftedOutput L a b s j + δ - a i ≡ b (s j) - a i [ZMOD L] := by
    simpa only [add_zero] using h
  have he := hm.eq
  rw [Int.emod_eq_of_lt h0 h1] at he
  change (b (s (Equiv.swap i j i)) - a i) % L = _
  rw [Equiv.swap_apply_left]
  exact he.symm

end

variable [Fintype I]

def total (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) : ℤ :=
  ∑ i, displacement L a b s i

def squares (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) : ℤ :=
  ∑ i, displacement L a b s i ^ 2

/-- The nonnegative edge exponent used by the determinant draft. -/
def edgeDisplacement (L : ℤ) (a b : I → ℤ) (i j : I) : ℕ :=
  ((b i - a j) % L).toNat

/-- The natural-number polynomial exponent is exactly the weighted
integer cost of the periodic matching. -/
theorem nat_cost_cast (L : ℤ) (hL : 0 < L) (a b : I → ℤ)
    (W : ℕ) (s : Equiv.Perm I) :
    (FourierMinor.cost (edgeDisplacement L a b) W s : ℤ) =
      (W : ℤ) * total L a b s + squares L a b s := by
  unfold FourierMinor.cost total squares
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold edgeDisplacement displacement
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hL))]

variable [DecidableEq I]

/-- The two-term change in a finite sum. This is needed because the
periodic exchange changes two residue classes, not infinitely many terms. -/
private theorem sum_two_change (i j : I) (hij : i ≠ j) (f g : I → ℤ)
    (h : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    (∑ k, g k) - (∑ k, f k) = g i + g j - (f i + f j) := by
  classical
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset I).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have split (v : I → ℤ) : (∑ k, v k) =
      (∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, v k) + v j + v i := by
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ hi]
  have ht : (∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, g k) =
      ∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, f k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hj' := Finset.mem_erase.mp hk
    have hi' := Finset.mem_erase.mp hj'.2
    exact h k hi'.1 hj'.1
  rw [split g, split f, ht]
  ring

/-- A descent in the periodically lifted matching gives an admissible
finite permutation with identical first cost and strictly smaller second
cost. No independent-edge assumption is made. -/
theorem swap_descent (L m : ℤ) (a b : I → ℤ) (s : Equiv.Perm I)
    (i j : I) (hij : i ≠ j) (hL : 0 < L) (hm : m < L)
    (ha : admissible L m a b s) (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L])
    (hx : a i < a j + δ)
    (hy : liftedOutput L a b s j + δ < liftedOutput L a b s i) :
    let s' := (Equiv.swap i j).trans s
    admissible L m a b s' ∧ total L a b s' = total L a b s ∧
      squares L a b s' < squares L a b s := by
  let s' := (Equiv.swap i j).trans s
  let x := a i
  let x' := a j + δ
  let y := liftedOutput L a b s i
  let y' := liftedOutput L a b s j + δ
  have hd₀ : y - x = displacement L a b s i := by
    dsimp [x,y,liftedOutput]
    ring
  have hd₁ : y' - x' = displacement L a b s j := by
    dsimp [x',y',liftedOutput]
    ring
  have hn (k : I) : 0 ≤ displacement L a b s k :=
    Int.emod_nonneg _ (ne_of_gt hL)
  obtain ⟨h₀,h₁,hs,hq⟩ := uncross x x' y y' m hx hy
    (by rw [hd₀]; exact hn i) (by rw [hd₀]; exact ha i)
    (by rw [hd₁]; exact hn j) (by rw [hd₁]; exact ha j)
  have he₀ : displacement L a b s' i = y' - x :=
    exchanged_displacement L a b s i j δ hδ h₀.1 (lt_of_le_of_lt h₀.2 hm)
  have hneg : -δ ≡ 0 [ZMOD L] := by simpa only [neg_zero] using hδ.neg
  have h₂ : liftedOutput L a b s i + (-δ) - a j = y - x' := by
    dsimp [y,x']
    ring
  have hsame : (Equiv.swap j i).trans s = s' := by
    change (Equiv.swap j i).trans s = (Equiv.swap i j).trans s
    rw [Equiv.swap_comm j i]
  have he₁ : displacement L a b s' j = y - x' := by
    have h := exchanged_displacement L a b s j i (-δ) hneg
      (by rw [h₂]; exact h₁.1) (by rw [h₂]; exact lt_of_le_of_lt h₁.2 hm)
    rw [hsame,h₂] at h
    exact h
  have hrest (k : I) (ki : k ≠ i) (kj : k ≠ j) :
      displacement L a b s' k = displacement L a b s k := by
    change (b (s (Equiv.swap i j k)) - a k) % L = (b (s k) - a k) % L
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  change admissible L m a b s' ∧ total L a b s' = total L a b s ∧
    squares L a b s' < squares L a b s
  refine ⟨?_,?_,?_⟩
  · intro k
    by_cases ki : k = i
    · subst k
      rw [he₀]
      exact h₀.2
    by_cases kj : k = j
    · subst k
      rw [he₁]
      exact h₁.2
    rw [hrest k ki kj]
    exact ha k
  · have h := sum_two_change i j hij (displacement L a b s)
      (displacement L a b s') hrest
    rw [he₀,he₁,←hd₀,←hd₁,hs,sub_self] at h
    exact sub_eq_zero.mp h
  · have h := sum_two_change i j hij (fun k => displacement L a b s k ^ 2)
      (fun k => displacement L a b s' k ^ 2) (fun k ki kj => by rw [hrest k ki kj])
    change squares L a b s' - squares L a b s = _ at h
    rw [he₀,he₁,←hd₀,←hd₁] at h
    linarith only [h,hq]

/-- The minimizer in the original lexicographic argument cannot have a
cyclic descent. Apply with δ=0 for adjacent representatives and δ=L
for the last-to-first pair. -/
theorem minimum_no_descent (L m : ℤ) (a b : I → ℤ) (s : Equiv.Perm I)
    (hL : 0 < L) (hm : m < L) (ha : admissible L m a b s)
    (hmin : ∀ t : Equiv.Perm I, admissible L m a b t →
      total L a b t = total L a b s → squares L a b s ≤ squares L a b t)
    (i j : I) (hij : i ≠ j) (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L])
    (hx : a i < a j + δ) :
    liftedOutput L a b s i ≤ liftedOutput L a b s j + δ := by
  by_contra! hy
  obtain ⟨had,ht,hq⟩ := swap_descent L m a b s i j hij hL hm ha δ hδ hx hy
  exact (not_lt_of_ge (hmin _ had ht)) hq

/-- A cyclic descent strictly decreases the actual determinant exponent,
including a crossing at the period boundary. The large-weight bound is
only needed later to compare different first costs. -/
theorem nat_cost_lt_of_descent (L m : ℤ) (a b : I → ℤ)
    (W : ℕ) (s : Equiv.Perm I) (i j : I) (hij : i ≠ j)
    (hL : 0 < L) (hm : m < L) (ha : admissible L m a b s)
    (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L]) (hx : a i < a j + δ)
    (hy : liftedOutput L a b s j + δ < liftedOutput L a b s i) :
    FourierMinor.cost (edgeDisplacement L a b) W ((Equiv.swap i j).trans s) <
      FourierMinor.cost (edgeDisplacement L a b) W s := by
  obtain ⟨_,ht,hq⟩ := swap_descent L m a b s i j hij hL hm ha δ hδ hx hy
  have h : (FourierMinor.cost (edgeDisplacement L a b) W ((Equiv.swap i j).trans s) : ℤ) <
      (FourierMinor.cost (edgeDisplacement L a b) W s : ℤ) := by
    rw [nat_cost_cast L hL a b W, nat_cost_cast L hL a b W, ht]
    linarith only [hq]
  exact_mod_cast h

/-- Existence of a minimum of the actual polynomial exponent, and absence
of all lifted descents in that minimum. The remaining uniqueness step
must identify the ordered periodic lists and their integer shifts. -/
theorem exists_minimum_no_descent (L m : ℤ) (a b : I → ℤ) (W : ℕ)
    (hL : 0 < L) (hm : m < L) (s₀ : Equiv.Perm I)
    (ha : admissible L m a b s₀) :
    ∃ s : Equiv.Perm I, admissible L m a b s ∧
      (∀ t : Equiv.Perm I, admissible L m a b t →
        FourierMinor.cost (edgeDisplacement L a b) W s ≤
          FourierMinor.cost (edgeDisplacement L a b) W t) ∧
      ∀ i j : I, i ≠ j → ∀ δ : ℤ, δ ≡ 0 [ZMOD L] →
        a i < a j + δ → liftedOutput L a b s i ≤ liftedOutput L a b s j + δ := by
  classical
  let S : Finset (Equiv.Perm I) := Finset.univ.filter (admissible L m a b)
  have hS : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, ha⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image S
    (FourierMinor.cost (edgeDisplacement L a b) W) hS
  have hsa := (Finset.mem_filter.mp hs).2
  have hle (t : Equiv.Perm I) (ht : admissible L m a b t) :=
    hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  refine ⟨s,hsa,hle,?_⟩
  intro i j hij δ hδ hx
  by_contra! hy
  obtain ⟨had,_,_⟩ := swap_descent L m a b s i j hij hL hm hsa δ hδ hx hy
  exact (not_lt_of_ge (hle _ had))
    (nat_cost_lt_of_descent L m a b W s i j hij hL hm hsa δ hδ hx hy)

end ResearchVerification.Friedland.RectH2.FourierCyclicSwap
end

section

/-! Finite-representative implementation of cdf0c916 §2's ordered
periodic shift uniqueness. No new rank or geometric assumption. -/
namespace ResearchVerification.Friedland.RectH2.FourierCyclicOrder
open scoped BigOperators
open FourierCyclicSwap

private theorem gap_of_same_residue (L x y : ℤ) (hL : 0 < L)
    (hmod : x % L = y % L) (hxy : y < x) : L ≤ x - y := by
  by_contra! hlt
  have h : x ≡ y [ZMOD L] := hmod
  have hz := h.sub_right y
  rw [sub_self] at hz
  have he := hz.eq
  rw [Int.emod_eq_of_lt (show 0 ≤ x - y by omega) hlt] at he
  have hzero : (0 : ℤ) % L = 0 := Int.emod_eq_of_lt (le_refl 0) hL
  rw [hzero] at he
  omega

/-- Two increasing periodic matchings use the same lifted output window
if their total displacement is the same. This is the finite form of
'sum determines the integer shift', avoiding infinite-list transports. -/
theorem same_window {I : Type*} [Fintype I] (L : ℤ) (hL : 0 < L)
    (f g : I → ℤ) (hmod : ∀ i, f i % L = g i % L)
    (hf : ∀ i j, f i < f j + L) (hg : ∀ i j, g i < g j + L)
    (hs : ∑ i, f i = ∑ i, g i) : f = g := by
  classical
  have aux (u v : I → ℤ) (huv : ∀ i, u i % L = v i % L)
      (hu : ∀ i j, u i < u j + L) (hv : ∀ i j, v i < v j + L)
      (hsum : ∑ i, u i = ∑ i, v i) : ∀ i, u i ≤ v i := by
    intro i
    by_contra! hi
    have hle : ∀ j, v j ≤ u j := by
      intro j
      by_contra! hj
      have hp := gap_of_same_residue L (u i) (v i) hL (huv i) hi
      have hq := gap_of_same_residue L (v j) (u j) hL (huv j).symm hj
      linarith only [hp, hq, hu i j, hv j i]
    have hlt : (∑ j, v j) < ∑ j, u j :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
    exact (ne_of_lt hlt) hsum.symm
  funext i
  exact le_antisymm (aux f g hmod hf hg hs i)
    (aux g f (fun j => (hmod j).symm) hg hf hs.symm i)

/-- Sorted finite enumerations of the same set coincide. The strong
induction is on a finite index, not on a new research parameter. -/
private theorem ordered_same_range {k : ℕ} (f g : Fin k → ℤ)
    (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ i, ∃ j, g j = f i) (hgf : ∀ i, ∃ j, f j = g i) : f = g := by
  have h : ∀ n : ℕ, ∀ i : Fin k, i.val = n → f i = g i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      apply le_antisymm
      · by_contra! hlt
        obtain ⟨j,hj⟩ := hgf i
        have hji : j < i := by
          by_contra! hh
          have hh' := hf.monotone hh
          omega
        have hjv : j.val < n := by rw [← hi]; exact hji
        have he := ih j.val hjv j rfl
        have hcontra := hg hji
        omega
      · by_contra! hlt
        obtain ⟨j,hj⟩ := hfg i
        have hji : j < i := by
          by_contra! hh
          have hh' := hg.monotone hh
          omega
        have hjv : j.val < n := by rw [← hi]; exact hji
        have he := ih j.val hjv j rfl
        have hcontra := hf hji
        omega
  funext i
  exact h i.val i rfl

variable {k : ℕ}

private theorem output_mod (L : ℤ) (a b : Fin k → ℤ)
    (s : Equiv.Perm (Fin k)) (i : Fin k) :
    liftedOutput L a b s i % L = b (s i) % L := by
  change (a i + (b (s i) - a i) % L) % L = _
  calc
    _ = (a i % L + ((b (s i) - a i) % L) % L) % L := Int.add_emod _ _ _
    _ = (a i % L + (b (s i) - a i) % L) % L := by rw [Int.emod_emod]
    _ = (a i + (b (s i) - a i)) % L := (Int.add_emod _ _ _).symm
    _ = _ := by rw [show a i + (b (s i) - a i) = b (s i) by ring]

/-- The absence of a cyclic descent includes the last-to-first boundary. -/
def NoDescent (L : ℤ) (a b : Fin k → ℤ) (s : Equiv.Perm (Fin k)) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∀ δ : ℤ, δ ≡ 0 [ZMOD L] →
    a i < a j + δ → liftedOutput L a b s i ≤ liftedOutput L a b s j + δ

private theorem output_injective (L : ℤ) (a b : Fin k → ℤ)
    (hb : Function.Injective (fun i => b i % L))
    (s : Equiv.Perm (Fin k)) : Function.Injective (liftedOutput L a b s) := by
  intro i j h
  apply s.injective
  apply hb
  change b (s i) % L = b (s j) % L
  calc
    _ = liftedOutput L a b s i % L := (output_mod L a b s i).symm
    _ = liftedOutput L a b s j % L := congrArg (fun z : ℤ => z % L) h
    _ = _ := output_mod L a b s j

private theorem output_spread (L : ℤ) (hL : 0 < L) (a b : Fin k → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (s : Equiv.Perm (Fin k)) (hn : NoDescent L a b s) (i j : Fin k) :
    liftedOutput L a b s i < liftedOutput L a b s j + L := by
  by_cases hij : i = j
  · subst j
    linarith
  have h := hn i j hij L (by simp [Int.ModEq]) (by linarith [ (ha i).2, (ha j).1])
  apply lt_of_le_of_ne h
  intro he
  have hm := congrArg (fun x : ℤ => x % L) he
  have hj : (liftedOutput L a b s j + L) % L = liftedOutput L a b s j % L := by
    rw [Int.add_emod]
    simp
  rw [hj, output_mod L a b s i, output_mod L a b s j] at hm
  exact hij (s.injective (hb hm))

private theorem output_strictMono (L : ℤ) (a b : Fin k → ℤ)
    (ha : StrictMono a) (hb : Function.Injective (fun i => b i % L))
    (s : Equiv.Perm (Fin k)) (hn : NoDescent L a b s) :
    StrictMono (liftedOutput L a b s) := by
  intro i j hij
  have h := hn i j (ne_of_lt hij) 0 (by rfl) (by simpa using ha hij)
  rw [add_zero] at h
  exact lt_of_le_of_ne h (fun he => (ne_of_lt hij) (output_injective L a b hb s he))

/-- The precise missing uniqueness implication for two finite cyclic
matchings that have survived the original uncrossing step. -/
theorem equal_total_noDescent (L : ℤ) (hL : 0 < L) (a b : Fin k → ℤ)
    (ha : StrictMono a) (haRange : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (s t : Equiv.Perm (Fin k)) (hs : NoDescent L a b s) (ht : NoDescent L a b t)
    (he : total L a b s = total L a b t) : s = t := by
  let f : Fin k → ℤ := fun j => liftedOutput L a b s (s.symm j)
  let g : Fin k → ℤ := fun j => liftedOutput L a b t (t.symm j)
  have hsum (p : Equiv.Perm (Fin k)) :
      (∑ j, liftedOutput L a b p (p.symm j)) = (∑ j, a j) + total L a b p := by
    rw [p.symm.bijective.sum_comp]
    unfold liftedOutput total
    rw [Finset.sum_add_distrib]
  have hfg : f = g := same_window L hL f g
    (fun j => by dsimp [f,g]; rw [output_mod, output_mod]; simp)
    (fun i j => output_spread L hL a b haRange hb s hs (s.symm i) (s.symm j))
    (fun i j => output_spread L hL a b haRange hb t ht (t.symm i) (t.symm j))
    (by dsimp [f,g]; rw [hsum s, hsum t, he])
  have hrange (i : Fin k) : liftedOutput L a b t (t.symm (s i)) = liftedOutput L a b s i := by
    have h := congrFun hfg (s i)
    simpa [f,g] using h.symm
  have hrange' (i : Fin k) : liftedOutput L a b s (s.symm (t i)) = liftedOutput L a b t i := by
    have h := congrFun hfg (t i)
    simpa [f,g] using h
  have hsort := ordered_same_range _ _ (output_strictMono L a b ha hb s hs)
    (output_strictMono L a b ha hb t ht)
    (fun i => ⟨t.symm (s i), hrange i⟩) (fun i => ⟨s.symm (t i), hrange' i⟩)
  apply Equiv.ext
  intro i
  apply hb
  change b (s i) % L = b (t i) % L
  calc
    _ = liftedOutput L a b s i % L := (output_mod L a b s i).symm
    _ = liftedOutput L a b t i % L := congrArg (fun z : ℤ => z % L) (congrFun hsort i)
    _ = _ := output_mod L a b t i

private theorem squares_bounds (L m : ℤ) (hL : 0 < L) (hm : 0 ≤ m)
    (a b : Fin k → ℤ) (s : Equiv.Perm (Fin k)) (hs : admissible L m a b s) :
    0 ≤ squares L a b s ∧ squares L a b s ≤ (k : ℤ) * m^2 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg (displacement L a b s i))
  · unfold squares
    calc
      _ ≤ ∑ _i : Fin k, m^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : 0 ≤ displacement L a b s i := Int.emod_nonneg _ (ne_of_gt hL)
        have hp := mul_nonneg (sub_nonneg.mpr (hs i)) (add_nonneg hm h0)
        nlinarith only [hp]
      _ = _ := by simp

private theorem equal_weighted_total (L m : ℤ) (hL : 0 < L) (hm : 0 ≤ m)
    (a b : Fin k → ℤ) (W : ℕ) (hW : (k : ℤ) * m^2 < (W : ℤ))
    (s t : Equiv.Perm (Fin k)) (hs : admissible L m a b s) (ht : admissible L m a b t)
    (he : FourierMinor.cost (edgeDisplacement L a b) W s =
      FourierMinor.cost (edgeDisplacement L a b) W t) : total L a b s = total L a b t := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) he
  rw [nat_cost_cast L hL a b W, nat_cost_cast L hL a b W] at h
  obtain ⟨hs0,hs1⟩ := squares_bounds L m hL hm a b s hs
  obtain ⟨ht0,ht1⟩ := squares_bounds L m hL hm a b t ht
  rcases lt_trichotomy (total L a b s) (total L a b t) with hlt | hEq | hgt
  · have hh := FourierUncrossing.weighted_cost_lt _ _ _ _ _ _ hW hs0 hs1 ht0 (Or.inl hlt)
    exact ((ne_of_lt hh) h).elim
  · exact hEq
  · have hh := FourierUncrossing.weighted_cost_lt _ _ _ _ _ _ hW ht0 ht1 hs0 (Or.inl hgt)
    exact ((ne_of_lt hh) h.symm).elim

/-- The original finite minimization now has a unique minimizer, not
merely one with no descent. Its natural cost is the determinant degree. -/
theorem unique_minimum (L m : ℤ) (hL : 0 < L) (hm0 : 0 ≤ m) (hm : m < L)
    (a b : Fin k → ℤ) (ha : StrictMono a) (haRange : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (W : ℕ) (hW : (k : ℤ) * m^2 < (W : ℤ))
    (s₀ : Equiv.Perm (Fin k)) (hs₀ : admissible L m a b s₀) :
    ∃ s : Equiv.Perm (Fin k), admissible L m a b s ∧
      ∀ t : Equiv.Perm (Fin k), t ≠ s → admissible L m a b t →
        FourierMinor.cost (edgeDisplacement L a b) W s <
          FourierMinor.cost (edgeDisplacement L a b) W t := by
  obtain ⟨s,hs,hmin,hord⟩ := exists_minimum_no_descent L m a b W hL hm s₀ hs₀
  refine ⟨s,hs,?_⟩
  intro t hne ht
  apply lt_of_le_of_ne (hmin t ht)
  intro he
  have hto : NoDescent L a b t := by
    intro i j hij δ hδ hx
    by_contra! hy
    obtain ⟨had,_,_⟩ := swap_descent L m a b t i j hij hL hm ht δ hδ hx hy
    have hlt := nat_cost_lt_of_descent L m a b W t i j hij hL hm ht δ hδ hx hy
    have hle := hmin ((Equiv.swap i j).trans t) had
    rw [he] at hle
    exact (not_lt_of_ge hle) hlt
  have htEq := equal_weighted_total L m hL hm0 a b W hW s t hs ht he
  exact hne (equal_total_noDescent L hL a b ha haRange hb s t hord hto htEq).symm

/-- Local matched-minor statement of cdf0c916 §2. Hall existence and
Fourier basis conversion are separate original obligations. -/
theorem band_det_ne_zero (L m : ℤ) (hL : 0 < L) (hm0 : 0 ≤ m) (hm : m < L)
    (a b : Fin k → ℤ) (ha : StrictMono a) (haRange : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (W : ℕ) (hW : (k : ℤ) * m^2 < (W : ℤ))
    (s₀ : Equiv.Perm (Fin k)) (hs₀ : admissible L m a b s₀) :
    (FourierMinor.band (fun i j => (b i - a j) % L ≤ m)
      (edgeDisplacement L a b) W).det ≠ 0 := by
  obtain ⟨s,hs,hmin⟩ := unique_minimum L m hL hm0 hm a b ha haRange hb W hW s₀ hs₀
  exact FourierMinor.det_ne_zero_of_unique_min _ _ _ s hs hmin

end ResearchVerification.Friedland.RectH2.FourierCyclicOrder
end
end


section
/- MatchedMinor -/

/-!
The density gate yields a nonzero cyclic minor over the common parameter
ring, for any phase and any chosen subset of slots of the smaller side.
An arbitrary translate of the output set is allowed. In reversed time the
matrix is transposed and its determinant is unchanged.
-/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open FourierCyclicOrder FourierCyclicSwap

variable {k : ℕ} {A u B C L m : ℤ}

/-- Match every selected input at a dense output within its forward band.
The transfer from the preceding band uses y = aᵢ + m. -/
theorem matched_minor (hA : 0 < A) (hu : 0 < u) (hB : 0 < B) (hC : 0 < C)
    (huA : u ≤ A) (hd : C*A ≤ B*u) (hg : A - (Int.gcd A u : ℤ) ≤ m*u)
    (hL : 0 < L) (ha : A ∣ L) (hb : B ∣ L) (hm : 0 ≤ m) (hmL : m < L)
    (s t : ℤ) (a : Fin k → ℤ) (ho : StrictMono a)
    (hr : ∀ i, 0 ≤ a i ∧ a i < L) (hs : ∀ i, hit B C (a i+s))
    (W : ℕ) (hW : (k : ℤ)*m^2 < (W : ℤ)) :
    ∃ b : Fin k → ℤ, (∀ i, hit A u (b i+t)) ∧
      Function.Injective (fun i => b i % L) ∧
      (∀ i, a i ≤ b i ∧ b i ≤ a i+m) ∧
      (FourierMinor.band (fun i j => (b i-a j) % L ≤ m)
        (edgeDisplacement L a b) W).det ≠ 0 := by
  obtain ⟨f,hf,_,hi⟩ := cyclic_band hA hu hB hC huA hd hg hL ha hb (s-m-t)
  let y := fun i => a i+m+t
  let b := fun i => f (y i)-t
  have hy (i) : hit B C (y i+(s-m-t)) := by
    rw [show y i+(s-m-t)=a i+s by dsimp [y];ring]
    exact hs i
  have hp (i) : hit A u (b i+t) := by
    dsimp [b]
    rw [sub_add_cancel]
    exact (hf _ (hy i)).1
  have hq (i) : a i ≤ b i ∧ b i ≤ a i+m := by
    have H := (hf _ (hy i)).2
    dsimp [b,y] at H ⊢
    omega
  have hn (i j) (hij : i < j) (he : b i % L = b j % L) : False := by
    have h1 := ho hij
    have h2 := (hr j).2
    have h3 := (hr i).1
    have hh : b i ≡ b j [ZMOD L] := he
    apply hi _ _ (hy i) (hy j) (by dsimp [y];omega) (by dsimp [y];omega)
    simpa only [b,sub_add_cancel] using (hh.add_right t).eq
  have hinj : Function.Injective (fun i => b i % L) := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hn _ _ hij he).elim
    · exact hij
    · exact (hn _ _ hij he.symm).elim
  refine ⟨b,hp,hinj,hq,band_det_ne_zero L m hL hm hmL a b ho hr hinj W hW (Equiv.refl _) ?_⟩
  intro i
  change (b i-a i) % L ≤ m
  have hh := hq i
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- SlotCount -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset

def slots (L : ℕ) (B C s : ℤ) : Finset ℕ :=
  (range L).filter (fun y => ((y:ℤ)+s)*C/B < ((y:ℤ)+s+1)*C/B)

theorem slots_spec {L : ℕ} {B C s : ℤ} {y : ℕ} :
    y ∈ slots L B C s ↔ y < L ∧ hit B C (y+s) := by
  simp only [slots,mem_filter,mem_range,hit]

theorem increment {B C : ℤ} (hB : 0 < B) (hC : 0 < C) (hCB : C ≤ B) (x : ℤ) :
    (if x*C/B < (x+1)*C/B then (1:ℤ) else 0) = (x+1)*C/B - x*C/B := by
  have h1 := Int.ediv_le_ediv hB (show x*C ≤ (x+1)*C by linarith)
  have h2 := Int.ediv_le_ediv hB (show (x+1)*C ≤ x*C+1*B by linarith)
  rw [Int.add_mul_ediv_right _ _ hB.ne'] at h2
  split <;> omega

theorem card_slots (L : ℕ) (B C s : ℤ) (hB : 0 < B) (hC : 0 < C)
    (hCB : C ≤ B) (hL : B ∣ (L : ℤ)) :
    ((slots L B C s).card : ℤ) = (L:ℤ)/B*C := by
  have calc1 : ((slots L B C s).card : ℤ) = ((L:ℤ)+s)*C/B - s*C/B := by
    unfold slots
    have sum1 (S : Finset ℕ) : (S.card : ℤ) = ∑ _i ∈ S,(1:ℤ) := by simp
    rw [sum1,Finset.sum_filter]
    have dd : ∀ i : ℕ, ((i:ℤ)+s+1)*C/B = (((i+1:ℕ):ℤ)+s)*C/B := by
      intro i
      rw [show ((i+1:ℕ):ℤ)+s = (i:ℤ)+s+1 by omega]
    simp_rw [increment hB hC hCB,dd]
    simpa using Finset.sum_range_sub (fun i : ℕ => ((i:ℤ)+s)*C/B) L
  rw [calc1, show ((L:ℤ)+s)*C=s*C+((L:ℤ)/B*C)*B by
        have hl := Int.mul_ediv_cancel_of_dvd hL
        linarith only [congrArg (fun x : ℤ => x*C) hl],Int.add_mul_ediv_right _ _ hB.ne']
  omega

/-- Enumeration of the complete smaller side, in strictly increasing order. -/
theorem enumerate (L : ℕ) (B C s : ℤ) :
    ∃ a : Fin (slots L B C s).card → ℤ, StrictMono a ∧
      (∀ i, 0 ≤ a i ∧ a i < (L : ℤ)) ∧ (∀ i, hit B C (a i+s)) ∧
      ∀ y : ℕ, y < L → hit B C (y+s) → ∃ i, a i = y := by
  let S := slots L B C s
  let a := S.orderEmbOfFin rfl
  have hd (i) := slots_spec.mp (S.orderEmbOfFin_mem rfl i)
  refine ⟨fun i => (a i : ℤ),fun i j hij => ?_,?_,?_,?_⟩
  · exact Int.ofNat_lt.mpr (a.strictMono hij)
  · exact fun i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (hd i).1⟩
  · exact fun i => (hd i).2
  · intro y hy hh
    have hm : y ∈ S := slots_spec.mpr ⟨hy,hh⟩
    have hp : y ∈ univ.image a := by rw [Finset.image_orderEmbOfFin_univ];exact hm
    obtain ⟨i,_,hiy⟩ := mem_image.mp hp
    exact ⟨i,congrArg Int.ofNat hiy⟩
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- CommonValue -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Polynomial
open scoped BigOperators

/-- The simultaneous choice has a single scalar parameter, including
for the evaluations used later in reciprocal denominators. -/
theorem avoid {I : Type*} [Fintype I] (p : I → ℂ[X]) (hp : ∀ i, p i ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ i, (p i).eval z ≠ 0 := by
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let P : ℂ[X] := X * ∏ i, p i
  have hn : P ≠ 0 := mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hp i)
  have he : ∃ z, P.eval z ≠ 0 := by
    by_contra! h
    exact hn (Polynomial.funext fun z => by rw [h,eval_zero])
  obtain ⟨z,hz⟩ := he
  simp only [P,eval_mul,eval_X,eval_prod] at hz
  refine ⟨z,left_ne_zero_of_mul hz,fun i => ?_⟩
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (Finset.mem_univ i)

noncomputable def denom (m W : ℕ) (v : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (m+1), X^(W*j+j^2) * C (v^j)

theorem denom_nonzero (m W : ℕ) (v : ℂ) : denom m W v ≠ 0 := by
  have he : (denom m W v).eval 0 = 1 := by
    rw [denom,eval_finsetSum,Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have h : W*i+i^2 ≠ 0 := by positivity
      simp [zero_pow h]
    · simp
  intro h
  rw [h,eval_zero] at he
  exact zero_ne_one he

/-- A single tuple γ_j = z^(Wj+j²) works on every orbit, including
all denominator tests; the leading coefficient is nonzero. -/
theorem common_scalar {I J : Type*} [Fintype I] [Fintype J]
    (P : I → ℂ[X]) (hp : ∀ i, P i ≠ 0) (v : J → ℂ) (m W : ℕ) :
    ∃ z : ℂ, z ≠ 0 ∧ z^(W*m+m^2) ≠ 0 ∧ (∀ i, (P i).eval z ≠ 0) ∧
      ∀ j, ∑ l ∈ Finset.range (m+1), z^(W*l+l^2) * (v j)^l ≠ 0 := by
  classical
  obtain ⟨z,hz,he⟩ := avoid (Sum.elim P (fun j => denom m W (v j)))
    (by rintro (i|j);exact hp i;exact denom_nonzero m W _)
  refine ⟨z,hz,pow_ne_zero _ hz,fun i => he (.inl i),fun j => ?_⟩
  have h : (denom m W (v j)).eval z ≠ 0 := he (.inr j)
  simpa only [denom,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C] using h

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- AllOrbits -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open FourierCyclicSwap Polynomial
open scoped BigOperators

variable {k : ℕ} {A u B C : ℤ}

noncomputable def complexBand (L m : ℤ) (a b : Fin k → ℤ) (W : ℕ) (z : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun i j => if (b i - a j) % L ≤ m
             then z^(W*edgeDisplacement L a b i j + (edgeDisplacement L a b i j)^2)
             else 0

theorem eval_det (L m : ℤ) (a b : Fin k → ℤ) (W : ℕ) (z : ℂ) :
    (FourierMinor.band (fun i j => (b i-a j) % L ≤ m)
      (edgeDisplacement L a b) W).det.eval z = (complexBand L m a b W z).det := by
  let M := FourierMinor.band (fun i j => (b i-a j) % L ≤ m) (edgeDisplacement L a b) W
  change evalRingHom z M.det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change eval z (M i j) = _
  by_cases h : (b i-a j) % L ≤ m <;> simp [M,FourierMinor.band,complexBand,h]

def covers (L : ℕ) (A u B C s t : ℤ) (a b : Fin k → ℤ) : Prop :=
    StrictMono a ∧
    (∀ i, 0 ≤ a i ∧ a i < (L : ℤ)) ∧
    (∀ i, hit B C (a i+s)) ∧
    (∀ y : ℕ, y < L → hit B C (y+s) → ∃ i, a i = y) ∧
    (∀ i, hit A u (b i+t)) ∧
    Function.Injective (fun i => b i % (L:ℤ))

/-- On every orbit choose *all* the sparse indices and a set of dense
indices of the same size. One common nonzero complex parameter gives
simultaneous full minors and all prescribed nonzero polynomial values. -/
theorem simultaneous {I J : Type*} [Fintype I] [Fintype J]
    (L m W : ℕ) (hL : 0 < (L:ℤ)) (hm : (m:ℤ) < L)
    (hA : 0 < A) (hu : 0 < u) (hB : 0 < B) (hC : 0 < C)
    (huA : u ≤ A) (hCB : C ≤ B) (hd : C*A ≤ B*u)
    (hg : A - (Int.gcd A u : ℤ) ≤ m*u)
    (ha : A ∣ (L:ℤ)) (hb : B ∣ (L:ℤ))
    (hk : (k:ℤ) = (L:ℤ)/B*C) (hW : (k:ℤ)*(m:ℤ)^2 < (W:ℤ))
    (s t : I → ℤ) (v : J → ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ z^(W*m+m^2) ≠ 0 ∧
      (∀ j, ∑ l ∈ Finset.range (m+1), z^(W*l+l^2) * (v j)^l ≠ 0) ∧
      ∀ i, ∃ a b : Fin k → ℤ, covers L A u B C (s i) (t i) a b ∧
        (complexBand L m a b W z).det ≠ 0 := by
  classical
  have aux (i : I) : ∃ a b : Fin k → ℤ,
      covers L A u B C (s i) (t i) a b ∧
      (FourierMinor.band (fun x y => (b x-a y) % (L:ℤ) ≤ m)
        (edgeDisplacement L a b) W).det ≠ 0 := by
    have hcard : (slots L B C (s i)).card = k :=
      Int.ofNat_inj.mp ((card_slots L B C (s i) hB hC hCB hb).trans hk.symm)
    have hs := enumerate L B C (s i)
    rw [hcard] at hs
    obtain ⟨a,ho,hr,hh,he⟩ := hs
    obtain ⟨b,hp,hq,_,hne⟩ := matched_minor hA hu hB hC huA hd hg hL ha hb
      (Int.natCast_nonneg m) hm (s i) (t i) a ho hr hh W hW
    exact ⟨a,b,⟨ho,hr,hh,he,hp,hq⟩,hne⟩
  choose a b hab using aux
  obtain ⟨z,hz,hp,hq,hv⟩ := common_scalar _ (fun i => (hab i).2) v m W
  refine ⟨z,hz,hp,hv,fun i => ⟨a i,b i,(hab i).1,?_⟩⟩
  rw [← eval_det]
  exact hq i

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- OrbitKernel -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open FourierCyclicSwap

variable {k L : ℕ} {A u B C m s t : ℤ}

/-- The full orbit map, with all permitted output rows. -/
noncomputable def orbit (L : ℕ) (m : ℤ) (a : Fin k → ℤ) (W : ℕ) (z : ℂ) :
    Matrix (Fin L) (Fin k) ℂ :=
  fun i j =>
    let d := ((i.val : ℤ) - a j) % (L:ℤ)
    if d ≤ m then z^(W*d.toNat + d.toNat^2) else 0

theorem hit_mod {x : ℤ} (hA : 0 < A) (ha : A ∣ (L:ℤ))
    (hx : hit A u (x+t)) : hit A u (x % (L:ℤ) + t) := by
  have h1 : x+t ≡ x % (L:ℤ)+t [ZMOD A] :=
    ((Int.mod_modEq x (L:ℤ)).symm.of_dvd ha).add_right t
  have h2 := hit_add hA (Int.modEq_iff_dvd.mp h1) hx
  rwa [add_sub_cancel] at h2

theorem kernel_from_minor (hL : 0 < (L:ℤ)) (hA : 0 < A) (ha : A ∣ (L:ℤ))
    (a b : Fin k → ℤ) (W : ℕ) (z : ℂ) (hc : covers L A u B C s t a b)
    (hn : (complexBand L m a b W z).det ≠ 0)
    (v : Fin k → ℂ)
    (hv : ∀ i : Fin L, hit A u ((i.val:ℤ)+t) → (orbit L m a W z).mulVec v i = 0) :
    v = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  funext i
  have hx := Int.emod_nonneg (b i) hL.ne'
  have hy := Int.emod_lt_of_pos (b i) hL
  let j : Fin L := ⟨(b i % (L:ℤ)).toNat,by omega⟩
  have hj : (j.val : ℤ) = b i % (L:ℤ) := Int.toNat_of_nonneg hx
  have hh : hit A u ((j.val:ℤ)+t) := by
    rw [hj]
    exact hit_mod hA ha (hc.2.2.2.2.1 i)
  have he : complexBand L m a b W z i = orbit L m a W z j := by
    funext r
    have hd : ((j.val:ℤ)-a r) % (L:ℤ) = (b i - a r) % (L:ℤ) := by
      rw [hj]
      exact ((Int.mod_modEq _ _).sub_right (a r)).eq
    simp only [complexBand,orbit,edgeDisplacement,hd]
  change (complexBand L m a b W z i) ⬝ᵥ v = 0
  rw [he]
  exact hv j hh

/-- After scalar specialization, the direct sum of all the orbit maps
has trivial kernel on its sparse side. No assumed matchings or minors. -/
theorem direct_sum_kernel {I J : Type*} [Fintype I] [Fintype J]
    (L m W : ℕ) (hL : 0 < (L:ℤ)) (hm : (m:ℤ) < L)
    (hA : 0 < A) (hu : 0 < u) (hB : 0 < B) (hC : 0 < C)
    (huA : u ≤ A) (hCB : C ≤ B) (hd : C*A ≤ B*u)
    (hg : A - (Int.gcd A u : ℤ) ≤ m*u)
    (ha : A ∣ (L:ℤ)) (hb : B ∣ (L:ℤ))
    (hk : (k:ℤ) = (L:ℤ)/B*C) (hW : (k:ℤ)*(m:ℤ)^2 < (W:ℤ))
    (s t : I → ℤ) (p : J → ℂ) :
    ∃ (z : ℂ) (a : I → Fin k → ℤ), z ≠ 0 ∧ z^(W*m+m^2) ≠ 0 ∧
      (∀ j, ∑ l ∈ Finset.range (m+1), z^(W*l+l^2) * (p j)^l ≠ 0) ∧
      (∀ i, StrictMono (a i) ∧ (∀ y : ℕ, y < L → hit B C (y+s i) → ∃ j, a i j=y) ∧
        (∀ j, 0 ≤ a i j ∧ a i j < (L:ℤ) ∧ hit B C (a i j+s i))) ∧
      ∀ v : I → Fin k → ℂ,
        (∀ i, ∀ r : Fin L, hit A u ((r.val:ℤ)+t i) →
          (orbit L m (a i) W z).mulVec (v i) r = 0) → v = 0 := by
  obtain ⟨z,hz,hp,hv,h⟩ :=
    simultaneous L m W hL hm hA hu hB hC huA hCB hd hg ha hb hk hW s t p
  choose a b hab using h
  refine ⟨z,a,hz,hp,hv,?_,?_⟩
  · intro i
    obtain ⟨ho,hr,hi,hh,_⟩ := (hab i).1
    exact ⟨ho,hh,fun j => ⟨(hr j).1,(hr j).2,hi j⟩⟩
  · intro v H
    funext i
    exact kernel_from_minor hL hA ha (a i) (b i) W z (hab i).1 (hab i).2 (v i) (H i)

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- OrbitSum -/

/-! From regularly spaced slots to the actual cyclic convolution.
The input vector is indexed by integer representatives with its period
expressed by congruence. No independence between coefficients is used. -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
open scoped BigOperators

variable {k L m W : ℕ} {B C s : ℤ}

theorem hit_congr {x y : ℤ} (hB : 0 < B) (hb : B ∣ (L:ℤ)) (h : x ≡ y [ZMOD (L:ℤ)])
    (hx : hit B C (x+s)) : hit B C (y+s) := by
  have hh := hit_add hB ((h.of_dvd hb).add_right s).dvd hx
  rwa [add_sub_cancel] at hh

theorem slot_projection (hL : 0 < (L:ℤ)) (hB : 0 < B) (hb : B ∣ (L:ℤ))
    (a : Fin k → ℤ) (ho : StrictMono a) (hr : ∀ i, 0 ≤ a i ∧ a i < (L:ℤ))
    (hs : ∀ i, hit B C (a i+s))
    (ha : ∀ y : ℕ, y < L → hit B C (y+s) → ∃ i, a i=y)
    (v : ℤ → ℂ) (hp : ∀ x y, x ≡ y [ZMOD (L:ℤ)] → v x = v y)
    (hz : ∀ x, ¬ hit B C (x+s) → v x = 0) (r d : ℤ) (hd : 0 ≤ d) (hdL : d < L) :
    (∑ i, if (r-a i) % (L:ℤ) = d then v (a i) else 0) = v (r-d) := by
  have key (i) : (r-a i) % (L:ℤ)=d ↔ a i=(r-d) % (L:ℤ) := by
    have h1 := Int.emod_eq_of_lt (hr i).1 (hr i).2
    have h2 := Int.emod_eq_of_lt hd hdL
    constructor
    · intro he
      have h : r-a i ≡ d [ZMOD (L:ℤ)] := he.trans h2.symm
      have ht := h.sub_left r
      rw [sub_sub_cancel] at ht
      exact h1.symm.trans ht.eq
    · intro he
      have h : a i ≡ r-d [ZMOD (L:ℤ)] := h1.trans he
      have ht := h.sub_left r
      rw [sub_sub_cancel] at ht
      exact ht.eq.trans h2
  simp_rw [key]
  have hc := Int.mod_modEq (r-d) (L:ℤ)
  by_cases hh : hit B C (r-d+s)
  · have h0 := Int.emod_nonneg (r-d) hL.ne'
    have h1 := Int.emod_lt_of_pos (r-d) hL
    have he : (((r-d) % (L:ℤ)).toNat:ℤ) = (r-d) % (L:ℤ) := Int.toNat_of_nonneg h0
    obtain ⟨i,hi⟩ := ha ((r-d) % (L:ℤ)).toNat (by omega)
      (by rw [he];exact hit_congr hB hb hc.symm hh)
    rw [he] at hi
    rw [sum_eq_single i]
    · rw [if_pos hi,hi];exact hp _ _ hc
    · intro j _ hji
      exact if_neg (fun heq => hji (ho.injective (heq.trans hi.symm)))
    · simp
  · rw [hz _ hh]
    apply sum_eq_zero
    intro i _
    apply if_neg
    intro hi
    have ht := hs i
    rw [hi] at ht
    exact hh (hit_congr hB hb hc ht)

theorem orbit_eq_sum (hm : (m:ℤ) < L) (hB : 0 < B) (hb : B ∣ (L:ℤ))
    (a : Fin k → ℤ) (ho : StrictMono a) (hr : ∀ i, 0 ≤ a i ∧ a i < (L:ℤ))
    (hs : ∀ i, hit B C (a i+s))
    (ha : ∀ y : ℕ, y < L → hit B C (y+s) → ∃ i, a i=y)
    (v : ℤ → ℂ) (hp : ∀ x y, x ≡ y [ZMOD (L:ℤ)] → v x = v y)
    (hz : ∀ x, ¬ hit B C (x+s) → v x = 0) (z : ℂ) (r : Fin L) :
    (orbit L m a W z).mulVec (fun i => v (a i)) r =
    ∑ d ∈ range (m+1), z^(W*d+d^2)*v (r.val-d : ℤ) := by
  have hL : 0 < (L:ℤ) := by omega
  have one (i : Fin k) :
      orbit L m a W z r i * v (a i) =
      ∑ d ∈ range (m+1), z^(W*d+d^2) *
        (if ((r.val:ℤ)-a i) % (L:ℤ) = d then v (a i) else 0) := by
    let l := ((r.val:ℤ)-a i) % (L:ℤ)
    have h0 : 0 ≤ l := Int.emod_nonneg _ hL.ne'
    change (if l ≤ m then z^(W*l.toNat+l.toNat^2) else 0) * v (a i) =
      ∑ d ∈ range (m+1), z^(W*d+d^2) * (if l = d then v (a i) else 0)
    by_cases h : l ≤ m
    · rw [if_pos h,sum_eq_single l.toNat]
      · rw [if_pos (Int.toNat_of_nonneg h0).symm]
      · intro j _ hj
        rw [if_neg (by omega),mul_zero]
      · intro hn
        rw [mem_range] at hn
        omega
    · rw [if_neg h,zero_mul]
      symm
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      rw [if_neg (by omega),mul_zero]
  change (∑ i, orbit L m a W z r i * v (a i)) = _
  simp_rw [one]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro d hd
  rw [mem_range] at hd
  rw [← mul_sum,slot_projection hL hB hb a ho hr hs ha v hp hz _ _ (by omega) (by omega)]

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Torus -/

/-! Two-dimensional Fourier-coordinate kernel. Writing the second coordinate
with a minus sign turns (e,t) ↦ (e+d,t-d) into a simultaneous shift. -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset

def periodic2 (B A : ℤ) (X : ℤ → ℤ → ℂ) : Prop :=
  ∀ x x' y y', x ≡ x' [ZMOD B] → y ≡ y' [ZMOD A] → X x y = X x' y'

def injectiveBand (B C A u : ℤ) (m : ℕ) (g : ℕ → ℂ) : Prop :=
  ∀ X : ℤ → ℤ → ℂ, periodic2 B A X →
    (∀ x y, ¬ hit B C x → X x y = 0) →
    (∀ x y, hit A u y → (∑ d ∈ range (m+1), g d * X (x-d) (y-d)) = 0) →
    ∀ x y, X x y = 0

private theorem representative (N : ℕ) (h : 0 < (N:ℤ)) (x : ℤ) :
    ∃ i : Fin N, x ≡ (i.val:ℤ) [ZMOD (N:ℤ)] := by
  have h0 := Int.emod_nonneg x h.ne'
  have h1 := Int.emod_lt_of_pos x h
  refine ⟨⟨(x % (N:ℤ)).toNat,by omega⟩,?_⟩
  change x ≡ (((x % (N:ℤ)).toNat):ℤ) [ZMOD (N:ℤ)]
  rw [Int.toNat_of_nonneg h0]
  exact (Int.mod_modEq x _).symm

theorem torus_injective {J : Type*} [Fintype J]
    (A B L m : ℕ) (u C : ℤ) (hL : 0 < (L:ℤ)) (hm : (m:ℤ) < L)
    (hA : 0 < (A:ℤ)) (hu : 0 < u) (hB : 0 < (B:ℤ)) (hC : 0 < C)
    (huA : u ≤ A) (hCB : C ≤ B) (hd : C*A ≤ B*u)
    (hg : (A:ℤ) - (Int.gcd (A:ℤ) u : ℤ) ≤ m*u)
    (ha : (A:ℤ) ∣ (L:ℤ)) (hb : (B:ℤ) ∣ (L:ℤ)) (p : J → ℂ) :
    ∃ g : ℕ → ℂ, g 0 = 1 ∧ g m ≠ 0 ∧
      (∀ j, ∑ d ∈ range (m+1), g d * (p j)^d ≠ 0) ∧
      injectiveBand B C A u m g := by
  let k := (slots L B C 0).card
  let W := k*m^2+1
  have hW : (k:ℤ)*(m:ℤ)^2 < W := by
    dsimp [W]
    omega
  let s := fun i : Fin B × Fin A => (i.1.val:ℤ)
  let t := fun i : Fin B × Fin A => (i.2.val:ℤ)
  obtain ⟨z,a,_,hlead,hnz,hslots,hker⟩ := direct_sum_kernel L m W hL hm hA hu hB hC
    huA hCB hd hg ha hb (card_slots L B C 0 hB hC hCB hb) hW s t p
  refine ⟨fun d => z^(W*d+d^2),by simp,hlead,hnz,?_⟩
  intro X hper hsupp heqs
  let f := fun (i : Fin B × Fin A) (r : ℤ) => X (r+s i) (r+t i)
  let v := fun i j => f i (a i j)
  have hv : v = 0 := by
    apply hker
    intro i r hr
    have hp (x y : ℤ) (he : x ≡ y [ZMOD (L:ℤ)]) : f i x = f i y :=
      hper _ _ _ _ ((he.of_dvd hb).add_right _) ((he.of_dvd ha).add_right _)
    have hn (x : ℤ) (hh : ¬ hit B C (x+s i)) : f i x = 0 := hsupp _ _ hh
    obtain ⟨ho,he,hh⟩ := hslots i
    have hrow := orbit_eq_sum (W:=W) hm hB hb (a i) ho
      (fun j => ⟨(hh j).1,(hh j).2.1⟩) (fun j => (hh j).2.2) he (f i) hp hn z r
    unfold v
    rw [hrow]
    refine Eq.trans ?_ (heqs ((r.val:ℤ)+s i) _ hr)
    apply sum_congr rfl
    intro d _
    dsimp [f]
    rw [show (r.val:ℤ)-d+s i=r.val+s i-d by ring,show (r.val:ℤ)-d+t i=r.val+t i-d by ring]
  intro x y
  obtain ⟨i,hi⟩ := representative B hB x
  obtain ⟨j,hj⟩ := representative A hA y
  rw [hper _ _ _ _ hi hj]
  by_cases h : hit B C (s (i,j))
  · have hz : hit B C (((0:ℕ):ℤ)+s (i,j)) := by simpa using h
    obtain ⟨q,hq⟩ := (hslots (i,j)).2.1 0 (by omega) hz
    have he := congrFun (congrFun hv (i,j)) q
    change X (a (i,j) q + s (i,j)) (a (i,j) q + t (i,j)) = 0 at he
    simpa only [hq,Int.natCast_zero,zero_add] using he
  · exact hsupp _ _ h

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- FourierTransform -/

/-!
Two Fourier changes of coordinates in the polynomial evaluation map.
Keep the original coefficients shared over every orbit. The sparse rows of
Z are represented by zero extension to the full set of residues.
-/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
open scoped Fin.CommRing
variable {A B : ℕ} [NeZero A] [NeZero B]

lemma rep_mod (N : ℕ) [NeZero N] (x : ℤ) :
    (((x : Fin N).val):ℤ) ≡ x [ZMOD (N:ℤ)] := by
  rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast NeZero.ne N : (N:ℤ) ≠ 0))]
  exact Int.mod_modEq _ _

lemma rep_eq {N : ℕ} [NeZero N] {x y : ℤ} (h : x ≡ y [ZMOD (N:ℤ)]) :
    (x : Fin N) = (y : Fin N) := by
  apply Fin.ext
  rw [Fin.val_intCast,Fin.val_intCast,h.eq]

lemma rep_val {N : ℕ} [NeZero N] (i : Fin N) :
    ((i.val:ℤ) : Fin N)=i := by
  apply Fin.ext
  rw [Fin.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
  simp

lemma pow_translate {N : ℕ} [NeZero N] (p : ℂ) (hp : p^N=1) (x : ℤ) (d : ℕ) :
    p^(x : Fin N).val * p^d = p^((x+d : ℤ) : Fin N).val := by
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ hp
  apply Int.natCast_modEq_iff.mp
  rw [Int.natCast_add]
  exact ((rep_mod N x).add_right (d:ℤ)).trans (rep_mod N (x+d)).symm

noncomputable def transform (μ : Fin A → ℂ) (Z : Fin B → Fin A → ℂ) (x y : ℤ) : ℂ :=
  ∑ j, Z (x : Fin B) j * μ j ^ ((-y : ℤ) : Fin A).val

theorem transform_periodic (μ : Fin A → ℂ) (Z : Fin B → Fin A → ℂ) :
    periodic2 B A (transform μ Z) := by
  intro x x' y y' hx hy
  unfold transform
  rw [rep_eq hx,rep_eq hy.neg]

theorem transform_faithful (μ : Fin A → ℂ) (hμ : Function.Injective μ)
    (Z : Fin B → Fin A → ℂ) (h : ∀ x y, transform μ Z x y = 0) : Z = 0 := by
  funext e
  change Z e = 0
  apply Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hμ)
  funext t
  have he := h (e.val:ℤ) (-(t.val:ℤ))
  unfold transform at he
  rw [neg_neg,rep_val,rep_val] at he
  exact he

noncomputable def poly (g : ℕ → ℂ) (m : ℕ) (p : ℂ) :=
   ∑ d ∈ range (m+1), g d * p^d

/-- The output in physical coordinates, with a negated second frequency. -/
noncomputable def physical (lam : Fin B → ℂ) (μ : Fin A → ℂ)
    (g : ℕ → ℂ) (m : ℕ) (Z : Fin B → Fin A → ℂ) (h : Fin B) (y : ℤ) :=
   ∑ e : Fin B, ∑ j : Fin A,
     lam h ^ e.val * μ j ^ ((-y : ℤ) : Fin A).val * Z e j * poly g m (lam h * μ j)

theorem shift_sum (lam : Fin B → ℂ) (μ : Fin A → ℂ)
    (hlam : ∀ i, lam i ^ B = 1) (hμ : ∀ j, μ j ^ A = 1)
    (g : ℕ → ℂ) (d : ℕ) (Z : Fin B → Fin A → ℂ) (h : Fin B) (y : ℤ) :
    (∑ e : Fin B, ∑ j : Fin A,
     lam h ^ e.val * μ j ^ ((-y : ℤ) : Fin A).val * Z e j * (g d * (lam h * μ j)^d)) =
    ∑ x : Fin B, lam h ^ x.val * (g d * transform μ Z ((x.val:ℤ)-d) (y-d)) := by
  rw [← (Equiv.subRight (d : Fin B)).sum_comp (fun e : Fin B =>
        ∑ j : Fin A, lam h ^ e.val * μ j ^ ((-y : ℤ) : Fin A).val * Z e j * (g d * (lam h * μ j)^d))]
  refine sum_congr rfl ?_
  intro x _
  have he : Equiv.subRight (d : Fin B) x = (((x.val:ℤ)-d:ℤ) : Fin B) := by
    change x - (d:Fin B) = _
    rw [Int.cast_sub,rep_val,Int.cast_natCast]
  rw [he]
  unfold transform
  rw [mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  have h1 := pow_translate (lam h) (hlam h) (x.val-d) d
  rw [sub_add_cancel,rep_val] at h1
  have h2 := pow_translate (μ j) (hμ j) (-y) d
  rw [mul_pow,← h1,show -(y-(d:ℤ)) = -y+d by ring,← h2]
  ring

theorem physical_eq (lam : Fin B → ℂ) (μ : Fin A → ℂ)
    (hlam : ∀ i, lam i ^ B = 1) (hμ : ∀ j, μ j ^ A = 1)
    (g : ℕ → ℂ) (m : ℕ) (Z : Fin B → Fin A → ℂ) (h : Fin B) (y : ℤ) :
    physical lam μ g m Z h y =
    ∑ x : Fin B, lam h ^ x.val *
       ∑ d ∈ range (m+1), g d * transform μ Z ((x.val:ℤ)-d) (y-d) := by
  unfold physical poly
  simp_rw [mul_sum]
  conv_lhs =>
    arg 2
    ext e
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun d _ => shift_sum lam μ hlam hμ g d Z h y

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Physical -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
open scoped Fin.CommRing
variable {A B : ℕ} [NeZero A] [NeZero B]

/-- The actual polynomial evaluation equations have zero kernel.
Here E is the set of balanced first frequencies, and H is the negative
of the balanced second frequencies. The coefficient family and all point
evaluations are shared, not independently chosen on each orbit. -/
theorem physical_kernel (lam : Fin B → ℂ) (μ : Fin A → ℂ)
    (hlam : ∀ i, lam i ^ B = 1) (hμ : ∀ j, μ j ^ A = 1)
    (il : Function.Injective lam) (im : Function.Injective μ)
    (C u : ℤ) (m : ℕ) (g : ℕ → ℂ) (hg : injectiveBand B C A u m g)
    (Z : Fin B → Fin A → ℂ)
    (hs : ∀ e : Fin B, ¬ hit B C (e.val:ℤ) → ∀ j, Z e j = 0)
    (he : ∀ y : ℤ, hit A u y → ∀ h, physical lam μ g m Z h y = 0) :
    Z = 0 := by
  apply transform_faithful μ im Z
  refine hg (transform μ Z) (transform_periodic _ _) ?_ ?_
  · intro x y hx
    have h0 : ¬ hit B C (((x : Fin B).val):ℤ) := by
      intro h
      apply hx
      have hper := hit_add (show 0 < (B:ℤ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)) (rep_mod B x).dvd h
      rwa [add_sub_cancel] at hper
    simp [transform,hs _ h0]
  · intro x y hy
    let F := fun r : Fin B =>
      ∑ d ∈ range (m+1), g d * transform μ Z ((r.val:ℤ)-d) (y-d)
    have hzero : (Matrix.vandermonde lam).mulVec F = 0 := by
      funext i
      exact (physical_eq lam μ hlam hμ g m Z i y).symm.trans (he y hy i)
    have hf := Matrix.eq_zero_of_mulVec_eq_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr il) hzero
    refine Eq.trans ?_ (congrFun hf (x:Fin B))
    unfold F
    refine sum_congr rfl ?_
    intro d _
    rw [transform_periodic μ Z _ _ _ _ ((rep_mod B x).symm.sub_right (d:ℤ)) (Int.ModEq.refl _)]

theorem physical_exists (lam : Fin B → ℂ) (μ : Fin A → ℂ)
    (hlam : ∀ i, lam i ^ B = 1) (hμ : ∀ j, μ j ^ A = 1)
    (il : Function.Injective lam) (im : Function.Injective μ)
    (m : ℕ) (u C : ℤ)
    (hu : 0 < u) (hC : 0 < C) (huA : u ≤ A) (hCB : C ≤ B) (hd : C*A ≤ B*u)
    (hg : (A:ℤ) - (Int.gcd (A:ℤ) u : ℤ) ≤ m*u)
    (hperiod : (m:ℤ) < Nat.lcm A B) :
    ∃ g : ℕ → ℂ, g 0 = 1 ∧ g m ≠ 0 ∧
      (∀ i j, poly g m (lam i * μ j) ≠ 0) ∧
      ∀ Z : Fin B → Fin A → ℂ,
        (∀ e : Fin B, ¬ hit B C (e.val:ℤ) → ∀ j, Z e j = 0) →
        (∀ y : ℤ, hit A u y → ∀ h, physical lam μ g m Z h y = 0) → Z = 0 := by
  have ha : (A:ℤ) ∣ (Nat.lcm A B:ℤ) := by exact_mod_cast Nat.dvd_lcm_left A B
  have hb : (B:ℤ) ∣ (Nat.lcm A B:ℤ) := by exact_mod_cast Nat.dvd_lcm_right A B
  obtain ⟨g,hg0,hgm,hp,hi⟩ :=
    torus_injective A B (Nat.lcm A B) m u C (by omega) hperiod (by omega) hu
      (by omega) hC huA hCB hd hg ha hb (fun r : Fin B × Fin A => lam r.1 * μ r.2)
  exact ⟨g,hg0,hgm,fun i j => hp (i,j),physical_kernel lam μ hlam hμ il im C u m g hi⟩

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Roots -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset

theorem nodes (n : ℕ) [NeZero n] :
    ∃ v : Fin n → ℂ, Function.Injective v ∧ (∀ i, v i ^ n = 1) ∧ ∀ i, v i ≠ 0 := by
  let w := Complex.exp (2 * Real.pi * Complex.I / n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  refine ⟨fun i => w^i.val,?_,?_,?_⟩
  · intro i j hij
    exact Fin.ext (hw.pow_inj i.isLt j.isLt hij)
  · intro i
    dsimp
    rw [← pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  · intro i
    exact pow_ne_zero _ (Complex.exp_ne_zero _)

/-- The injective side of §3 with concrete distinct complex nodes.
The coefficient of degree m can be normalized to one independently
for each column j because it is g m * μⱼ^m, which does not vanish. -/
theorem fourier_evaluation (A B : ℕ) [NeZero A] [NeZero B]
    (m : ℕ) (u C : ℤ) (hu : 0 < u) (hC : 0 < C)
    (huA : u ≤ A) (hCB : C ≤ B) (hd : C*A ≤ B*u)
    (hg : (A:ℤ) - (Int.gcd (A:ℤ) u : ℤ) ≤ m*u)
    (hperiod : (m:ℤ) < Nat.lcm A B) :
    ∃ (lam : Fin B → ℂ) (μ : Fin A → ℂ) (g : ℕ → ℂ),
      Function.Injective lam ∧ Function.Injective μ ∧
      (∀ i, lam i^B=1) ∧ (∀ j, μ j^A=1) ∧
      g 0 = 1 ∧ (∀ j, g m * μ j^m ≠ 0) ∧
      (∀ i j, poly g m (lam i * μ j) ≠ 0) ∧
      ∀ Z : Fin B → Fin A → ℂ,
        (∀ e : Fin B, ¬ hit B C (e.val:ℤ) → ∀ j, Z e j = 0) →
        (∀ y : ℤ, hit A u y → ∀ h, physical lam μ g m Z h y = 0) → Z = 0 := by
  obtain ⟨lam,il,hl,_⟩ := nodes B
  obtain ⟨μ,im,hm,hne⟩ := nodes A
  obtain ⟨g,hg0,hgm,hp,hi⟩ :=
    physical_exists lam μ hl hm il im m u C hu hC huA hCB hd hg hperiod
  exact ⟨lam,μ,g,il,im,hl,hm,hg0,fun j => mul_ne_zero hgm (pow_ne_zero _ (hne j)),hp,hi⟩

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Monic -/

/-! Normalize the actual polynomials column by column. At m ≥ lcm(A,B)
complete the degree by a polynomial vanishing at every first node. -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
open scoped Fin.CommRing
variable {A B : ℕ} [NeZero A] [NeZero B]

noncomputable def normalize (g : ℕ → ℂ) (m : ℕ) (x : ℂ) (d : ℕ) :=
  g d * x^d / (g m * x^m)

theorem eval_normalize (g : ℕ → ℂ) (m : ℕ) (x y : ℂ) :
    poly (normalize g m x) m y = poly g m (y*x) / (g m * x^m) := by
  unfold poly normalize
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [div_eq_mul_inv,mul_pow]
  ring

noncomputable def raiseDegree (v : ℕ → ℂ) (k m B d : ℕ) :=
  (if d ≤ k then v d else 0) + (if d=m then 1 else 0) - (if d=m-B then 1 else 0)

theorem raise_monic (v : ℕ → ℂ) {k m : ℕ} (hk : k < m) (h : B ≤ m) :
    raiseDegree v k m B m = 1 := by
  have hb : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  simp [raiseDegree,hk.not_ge,show m ≠ m-B by omega]

omit [NeZero B] in
theorem raise_eval (v : ℕ → ℂ) {k m : ℕ} (hk : k < m) (h : B ≤ m)
    (x : ℂ) (hx : x^B=1) : poly (raiseDegree v k m B) m x = poly v k x := by
  have h1 : ∑ d ∈ range (m+1), (if d ≤ k then v d else 0)*x^d = poly v k x := by
    simp only [ite_mul,zero_mul,← Finset.sum_filter,poly]
    have he : {d ∈ range (m+1) | d ≤ k} = range (k+1) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [he]
  have h2 (r : ℕ) (hr : r ≤ m) :
      (∑ d ∈ range (m+1), (if d=r then (1:ℂ) else 0)*x^d) = x^r := by
    simp [ite_mul,hr]
  have he : x^m = x^(m-B) := by
    calc
      x^m = x^((m-B)+B) := by rw [Nat.sub_add_cancel h]
      _ = x^(m-B) := by rw [pow_add,hx,mul_one]
  unfold poly raiseDegree
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change _ = poly v k x
  rw [h1,h2 _ le_rfl,h2 _ (Nat.sub_le _ _),he,add_sub_cancel_right]

/-- U is a selection of Fourier columns, Q a selection of Fourier rows.
The finite-domain conditions are written using zero extension. -/
def good (lam : Fin B → ℂ) (μ : Fin A → ℂ) (C u : ℤ)
    (m : ℕ) (v : Fin A → ℕ → ℂ) : Prop :=
    (∀ j, v j m = 1) ∧ (∀ h j, poly (v j) m (lam h) ≠ 0) ∧
    ∀ Z : Fin B → Fin A → ℂ,
      (∀ e : Fin B, ¬ hit B C (e.val:ℤ) → ∀ j, Z e j = 0) →
      (∀ y : ℤ, hit A u y → ∀ h,
        (∑ e : Fin B, ∑ j : Fin A, lam h^e.val * μ j^((-y:ℤ):Fin A).val *
          Z e j * poly (v j) m (lam h)) = 0) → Z = 0

theorem good_small (m : ℕ) (u C : ℤ) (hu : 0 < u) (hC : 0 < C)
    (huA : u ≤ A) (hCB : C ≤ B) (hd : C*A ≤ B*u)
    (hg : (A:ℤ) - (Int.gcd (A:ℤ) u : ℤ) ≤ m*u)
    (hperiod : (m:ℤ) < Nat.lcm A B) :
    ∃ (lam : Fin B → ℂ) (μ : Fin A → ℂ) (v : Fin A → ℕ → ℂ),
      Function.Injective lam ∧ Function.Injective μ ∧
      (∀ h, lam h^B=1) ∧ (∀ j, μ j^A=1) ∧ good lam μ C u m v := by
  obtain ⟨lam,μ,g,il,im,hl,hm,_,ht,hp,hi⟩ :=
    fourier_evaluation A B m u C hu hC huA hCB hd hg hperiod
  refine ⟨lam,μ,fun j => normalize g m (μ j),il,im,hl,hm,?_,?_,?_⟩
  · exact fun j => div_self (ht j)
  · intro h j
    rw [eval_normalize]
    exact div_ne_zero (hp h j) (ht j)
  · intro Z hs he
    let Z' := fun e j => Z e j / (g m * μ j^m)
    have hzero : Z' = 0 := by
      apply hi
      · intro e hn j
        simp [Z',hs e hn j]
      · intro y hy h
        refine Eq.trans ?_ (he y hy h)
        unfold physical
        refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
        rw [eval_normalize]
        dsimp [Z']
        ring
    funext e j
    exact (div_eq_zero_iff.mp (show Z e j / (g m * μ j^m) = 0 from
      congrFun (congrFun hzero e) j)).resolve_right (ht j)

theorem good_all (m : ℕ) (u C : ℤ) (hu : 0 < u) (hC : 0 < C)
    (huA : u ≤ A) (hCB : C ≤ B) (hd : C*A ≤ B*u)
    (hg : (A:ℤ) - (Int.gcd (A:ℤ) u : ℤ) ≤ m*u) :
    ∃ (lam : Fin B → ℂ) (μ : Fin A → ℂ) (v : Fin A → ℕ → ℂ),
      Function.Injective lam ∧ Function.Injective μ ∧
      (∀ h, lam h^B=1) ∧ (∀ j, μ j^A=1) ∧ good lam μ C u m v := by
  by_cases hp : m < Nat.lcm A B
  · exact good_small m u C hu hC huA hCB hd hg (by omega)
  let k := Nat.lcm A B - 1
  have hA : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
  have hB : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hl := Nat.lcm_pos hA hB
  have ha := Nat.le_of_dvd hl (Nat.dvd_lcm_left A B)
  have hb := Nat.le_of_dvd hl (Nat.dvd_lcm_right A B)
  have hh : k < m := by dsimp [k]; omega
  have hg' : (A:ℤ) - (Int.gcd (A:ℤ) u : ℤ) ≤ k*u := by
    have hn : (Int.gcd (A:ℤ) u : ℤ) ≠ 0 := by
      intro he
      have hx := Int.gcd_dvd_left (A:ℤ) u
      rw [he,zero_dvd_iff] at hx
      omega
    have ha' : (A:ℤ)-1 ≤ k := by dsimp [k];omega
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) (Int.natCast_nonneg k)
    omega
  obtain ⟨lam,μ,v,il,im,h1,h2,_,hne,hdet⟩ :=
    good_small k u C hu hC huA hCB hd hg' (by dsimp [k];omega)
  have hm : B ≤ m := by omega
  refine ⟨lam,μ,fun j => raiseDegree (v j) k m B,il,im,h1,h2,
    fun j => raise_monic _ hh hm,?_,?_⟩
  · intro i j
    rw [raise_eval _ hh hm _ (h1 i)]
    exact hne i j
  · intro Z hs he
    apply hdet Z hs
    intro y hy i
    simpa only [raise_eval _ hh hm _ (h1 i)] using he y hy i

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Compress -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
open scoped Fin.CommRing

variable {A B N F : ℕ}

theorem frequencies (hN : 0 < N) (hn : N ≤ B) :
    ∃ E : Fin N → Fin B, Function.Injective E ∧
      (∀ i, hit B N ((E i).val:ℤ)) ∧
      ∀ r : Fin B, hit B N (r.val:ℤ) → ∃ i, E i = r := by
  have hB : 0 < (B:ℤ) := by omega
  let S := slots B B N 0
  have h : S.card = N := by
    have he := card_slots B B N 0 hB (by omega) (by omega) (dvd_refl _)
    rw [Int.ediv_self hB.ne',one_mul] at he
    exact Int.ofNat_inj.mp he
  let e := S.orderEmbOfFin h
  have he (i) : e i < B ∧ hit B N ((e i):ℤ) := by
    have ha := slots_spec.mp (S.orderEmbOfFin_mem h i)
    simpa only [add_zero] using ha
  refine ⟨fun i => ⟨e i,(he i).1⟩,?_,fun i => (he i).2,?_⟩
  · exact fun i j hij => e.injective (congrArg Fin.val hij)
  · intro r hr
    have hm : r.val ∈ S := slots_spec.mpr ⟨r.isLt,by rw [add_zero];exact hr⟩
    have hh : r.val ∈ univ.image e := by rw [Finset.image_orderEmbOfFin_univ];exact hm
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    exact ⟨i,Fin.ext hi⟩

noncomputable def extendRows (E : Fin N → Fin B) (Z : Fin N → Fin A → ℂ) (e : Fin B) (j : Fin A) :=
  ∑ i, if E i = e then Z i j else 0

theorem extended_sum (E : Fin N → Fin B) (Z : Fin N → Fin A → ℂ)
    (a : Fin B → ℂ) (b c : Fin A → ℂ) :
    (∑ e, ∑ j, a e * b j * extendRows E Z e j * c j) =
      ∑ i, ∑ j, a (E i) * b j * Z i j * c j := by
  unfold extendRows
  simp_rw [mul_sum,sum_mul]
  conv_lhs =>
    arg 2
    ext e
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [mul_ite,ite_mul]

theorem extend_injective (E : Fin N → Fin B) (hi : Function.Injective E)
    (Z : Fin N → Fin A → ℂ) (hZ : extendRows E Z = 0) : Z = 0 := by
  funext i j
  have h := congrFun (congrFun hZ (E i)) j
  simpa [extendRows,hi.eq_iff] using h

variable [NeZero A]

/-- Kernel of the actual BF by NA map after removing the zero rows in
the Fourier representation. Variables are N × A, equations B × F. -/
def compressed (lam : Fin B → ℂ) (μ : Fin A → ℂ) (m : ℕ)
    (v : Fin A → ℕ → ℂ) (E : Fin N → Fin B) (H : Fin F → Fin A) : Prop :=
    ∀ Z : Fin N → Fin A → ℂ,
      (∀ (h : Fin B) (r : Fin F),
        (∑ i, ∑ j, lam h^(E i).val * μ j^(H r).val * Z i j * poly (v j) m (lam h)) = 0) →
      Z = 0

theorem compress_good {lam : Fin B → ℂ} {μ : Fin A → ℂ} {v : Fin A → ℕ → ℂ} {m : ℕ}
    (hg : good lam μ N F m v)
    (hN : 0 < N) (hn : N ≤ B) (hF : 0 < F) (hf : F ≤ A) :
    ∃ (E : Fin N → Fin B) (H : Fin F → Fin A),
      Function.Injective E ∧ Function.Injective H ∧ compressed lam μ m v E H := by
  obtain ⟨E,ie,he,_⟩ := frequencies hN hn
  obtain ⟨R,ir,_,hr⟩ := frequencies hF hf
  let H := fun i => -(R i)
  have ih : Function.Injective H := by
    intro i j hij
    exact ir (neg_injective hij)
  refine ⟨E,H,ie,ih,?_⟩
  intro Z hZ
  apply extend_injective E ie
  apply hg.2.2
  · intro e he' j
    apply sum_eq_zero
    intro i _
    apply if_neg
    rintro rfl
    exact he' (he i)
  · intro y hy h
    have hp : hit A F (((y:Fin A).val):ℤ) := by
      have ht := hit_add (show 0 < (A:ℤ) by omega) (rep_mod A y).symm.dvd hy
      rwa [add_sub_cancel] at ht
    obtain ⟨i,hi⟩ := hr _ hp
    have hhi : ((-y : ℤ) : Fin A) = H i := by
      dsimp [H]
      rw [hi,Int.cast_neg]
    rw [hhi]
    exact (extended_sum E Z (fun e => lam h^e.val) (fun j => μ j^(H i).val)
      (fun j => poly (v j) m (lam h))).trans (hZ h i)

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- RankTools -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
variable {A B N F : ℕ}

noncomputable def K (lam : Fin B → ℂ) (μ : Fin A → ℂ) (m : ℕ)
    (v : Fin A → ℕ → ℂ) (E : Fin N → Fin B) (H : Fin F → Fin A) :
    Matrix (Fin B × Fin F) (Fin N × Fin A) ℂ :=
  fun x y => lam x.1 ^ (E y.1).val * μ y.2 ^ (H x.2).val * poly (v y.2) m (lam x.1)

theorem full_cols {I J : Type} [Fintype J] [Fintype I] (M : Matrix I J ℂ)
    (hk : ∀ x, M.mulVec x = 0 → x = 0) : M.rank = Fintype.card J := by
  classical
  have hi : LinearIndependent ℂ M.transpose.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hz : M.mulVec f = 0 := by
      funext j
      simpa [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm] using congrFun hf j
    exact congrFun (hk f hz) i
  rw [← Matrix.rank_transpose]
  exact hi.rank_matrix

theorem columns {lam : Fin B → ℂ} {μ : Fin A → ℂ} {m : ℕ} {v : Fin A → ℕ → ℂ}
    {E : Fin N → Fin B} {H : Fin F → Fin A} (hc : compressed lam μ m v E H) :
    (K lam μ m v E H).rank = N*A := by
  suffices he : (K lam μ m v E H).rank = Fintype.card (Fin N × Fin A) by simpa using he
  apply full_cols
  intro x hx
  have hz : (fun i j => x (i,j)) = (0 : Fin N → Fin A → ℂ) := by
    apply hc
    intro h r
    have hy := congrFun hx (h,r)
    simp only [Matrix.mulVec,dotProduct,K,Fintype.sum_prod_type,Pi.zero_apply] at hy
    refine Eq.trans ?_ hy
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  funext q
  exact congrFun (congrFun hz q.1) q.2

/-- A selected Fourier matrix has full column rank; hence either set of
balanced frequencies may serve as the chosen full-rank factor. -/
theorem fourier_rank (lam : Fin B → ℂ) (E : Fin N → Fin B)
    (hi : Function.Injective lam) (hj : Function.Injective E) :
    (Matrix.of fun h i => lam h ^ (E i).val).rank = N := by
  suffices he : (Matrix.of fun h i => lam h ^ (E i).val).rank =
      Fintype.card (Fin N) by simpa using he
  apply full_cols
  intro x hx
  let w := fun e => ∑ i, if E i = e then x i else 0
  have hz : w = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
    funext h
    refine Eq.trans ?_ (congrFun hx h)
    change (∑ e : Fin B, lam h ^ e.val * w e) = ∑ i, lam h ^ (E i).val * x i
    simp only [w,mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  funext i
  simpa [w,hj.eq_iff] using congrFun hz (E i)

end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Dual -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
open scoped Fin.CommRing
variable {A B N F : ℕ}

variable [NeZero A] in
theorem compress_raw {lam : Fin B → ℂ} {μ : Fin A → ℂ} {g : ℕ → ℂ} {m : ℕ}
    (hg : ∀ Z : Fin B → Fin A → ℂ,
        (∀ e : Fin B, ¬ hit B N (e.val:ℤ) → ∀ j, Z e j = 0) →
        (∀ y : ℤ, hit A F y → ∀ h, physical lam μ g m Z h y = 0) → Z = 0)
    (hN : 0 < N) (hn : N ≤ B) (hF : 0 < F) (hf : F ≤ A) :
    ∃ (E : Fin N → Fin B) (H : Fin F → Fin A),
      Function.Injective E ∧ Function.Injective H ∧
      ∀ Z : Fin N → Fin A → ℂ,
      (∀ (h : Fin B) (r : Fin F),
        (∑ i, ∑ j, lam h^(E i).val * μ j^(H r).val * Z i j * poly g m (lam h * μ j)) = 0) →
      Z = 0 := by
  obtain ⟨E,ie,he,_⟩ := frequencies hN hn
  obtain ⟨R,ir,_,hr⟩ := frequencies hF hf
  let H := fun i => -(R i)
  have ih : Function.Injective H := by
    intro i j hij
    exact ir (neg_injective hij)
  refine ⟨E,H,ie,ih,?_⟩
  intro Z hZ
  apply extend_injective E ie
  apply hg
  · intro e he' j
    apply sum_eq_zero
    intro i _
    apply if_neg
    rintro rfl
    exact he' (he i)
  · intro y hy h
    have hp : hit A F (((y:Fin A).val):ℤ) := by
      have ht := hit_add (show 0 < (A:ℤ) by omega) (rep_mod A y).symm.dvd hy
      rwa [add_sub_cancel] at ht
    obtain ⟨i,hi⟩ := hr _ hp
    have hhi : ((-y : ℤ) : Fin A) = H i := by
      dsimp [H]
      rw [hi,Int.cast_neg]
    unfold physical
    rw [hhi]
    exact (extended_sum E Z (fun e => lam h^e.val) (fun j => μ j^(H i).val)
      (fun j => poly g m (lam h * μ j))).trans (hZ h i)

/-- Dualize the compressed unnormalized matrix. After transposition,
normalization multiplies complete columns and preserves the row rank. -/
theorem rows {lam : Fin B → ℂ} {μ : Fin A → ℂ} {m : ℕ} {g : ℕ → ℂ}
    {E : Fin N → Fin B} {H : Fin F → Fin A}
    (hne : ∀ j, g m * μ j^m ≠ 0)
    (hdual : ∀ Z : Fin F → Fin B → ℂ,
      (∀ (j : Fin A) (i : Fin N),
        (∑ r, ∑ h, μ j^(H r).val * lam h^(E i).val * Z r h * poly g m (μ j * lam h)) = 0) →
      Z = 0) :
    (K lam μ m (fun j => normalize g m (μ j)) E H).rank = B*F := by
  let M := K lam μ m (fun j => normalize g m (μ j)) E H
  suffices he : M.transpose.rank = Fintype.card (Fin B × Fin F) by
    rw [Matrix.rank_transpose] at he
    simpa [M] using he
  apply full_cols
  intro x hx
  have hz : (fun r h => x (h,r)) = (0 : Fin F → Fin B → ℂ) := by
    apply hdual
    intro j i
    have ht := congrFun hx (i,j)
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,M,K,Fintype.sum_prod_type,
      Pi.zero_apply,eval_normalize] at ht
    rw [sum_comm]
    refine Eq.trans ?_ ((congrArg (fun a => (g m * μ j^m)*a) ht).trans (mul_zero _))
    simp only [mul_sum]
    refine sum_congr rfl fun h _ => sum_congr rfl fun r _ => ?_
    rw [mul_comm (μ j) (lam h)]
    have aux (a b c d q : ℂ) (hq : q ≠ 0) :
        a*b*c*d = q*(b*a*(d/q)*c) := by
      field_simp
    exact aux _ _ _ _ _ (hne j)
  funext q
  exact congrFun (congrFun hz q.2) q.1
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- FullRank -/

/-!
Density gate of the two-Fourier repair for the actual polynomial linear map.
Our B is the number of nodes, A the number of polynomials, N the number of
chosen node frequencies, F the number of chosen polynomial frequencies.
The reference uses A,B,u,C in this order. The matrix has BF rows and NA columns.
-/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset

def realized (A B N F m r : ℕ) : Prop :=
    ∃ (lam : Fin B → ℂ) (μ : Fin A → ℂ) (v : Fin A → ℕ → ℂ)
        (E : Fin N → Fin B) (H : Fin F → Fin A),
      Function.Injective lam ∧ Function.Injective μ ∧
      (∀ h, lam h^B=1) ∧ (∀ j, μ j^A=1) ∧
      (∀ j, v j m = 1) ∧ (∀ h j, poly (v j) m (lam h) ≠ 0) ∧
      (Matrix.of fun h i => lam h ^ (E i).val).rank = N ∧
      (Matrix.of fun j f => μ j ^ (H f).val).rank = F ∧
      (K lam μ m v E H).rank = r

variable {A B N F m : ℕ}

theorem raise_realized {k r : ℕ} (hs : realized A B N F k r)
    (hk : k < m) (hp : 0 < B) (hb : B ≤ m) : realized A B N F m r := by
  let : NeZero B := ⟨hp.ne'⟩
  obtain ⟨lam,μ,v,E,H,il,im,hl,hm,_,he,hu,hq,hr⟩ := hs
  refine ⟨lam,μ,fun j => raiseDegree (v j) k m B,E,H,il,im,hl,hm,
    fun _ => raise_monic _ hk hb,?_,hu,hq,?_⟩
  · intro h j
    rw [raise_eval _ hk hb _ (hl h)]
    exact he h j
  · refine Eq.trans (congrArg Matrix.rank ?_) hr
    ext ij uv
    simp only [K,raise_eval _ hk hb _ (hl ij.1)]

theorem dense_output (hN : 0 < N) (hn : N ≤ B) (hF : 0 < F) (hf : F ≤ A)
    (hd : N*A ≤ B*F)
    (hg : (A:ℤ) - (Int.gcd (A:ℤ) (F:ℤ) : ℤ) ≤ (m:ℤ)*F) :
    realized A B N F m (N*A) := by
  let : NeZero B := ⟨by omega⟩
  let : NeZero A := ⟨by omega⟩
  obtain ⟨lam,μ,v,il,im,hl,hm,hgood⟩ := good_all (A:=A) (B:=B)
    m F N (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast hd) hg
  obtain ⟨E,H,ie,ih,hk⟩ := compress_good hgood hN hn hF hf
  exact ⟨lam,μ,v,E,H,il,im,hl,hm,hgood.1,hgood.2.1,
    fourier_rank lam E il ie,fourier_rank μ H im ih,columns hk⟩

theorem dense_input_small (hN : 0 < N) (hn : N ≤ B) (hF : 0 < F) (hf : F ≤ A)
    (hd : B*F ≤ N*A)
    (hg : (B:ℤ) - (Int.gcd (B:ℤ) (N:ℤ) : ℤ) ≤ (m:ℤ)*N)
    (hp : m < Nat.lcm B A) :
    realized A B N F m (B*F) := by
  let : NeZero B := ⟨by omega⟩
  let : NeZero A := ⟨by omega⟩
  have hh : F*B ≤ A*N := by rw [mul_comm F,mul_comm A];exact hd
  obtain ⟨μ,lam,g,im,il,hm,hl,_,ht,he,hi⟩ :=
    fourier_evaluation B A m N F (by omega) (by omega) (by omega)
      (by omega) (by exact_mod_cast hh) hg (by omega)
  have hm' (j) : μ j ≠ 0 := by
    intro h
    have ha := hm j
    rw [h,zero_pow (NeZero.ne A)] at ha
    exact zero_ne_one ha
  have hg' : g m ≠ 0 := left_ne_zero_of_mul (ht 0)
  have hne (j) := mul_ne_zero hg' (pow_ne_zero m (hm' j))
  obtain ⟨H,E,ih,ie,hdual⟩ := compress_raw hi hF hf hN hn
  refine ⟨lam,μ,fun j => normalize g m (μ j),E,H,il,im,hl,hm,
    fun j => div_self (hne j),?_,fourier_rank lam E il ie,fourier_rank μ H im ih,
    rows hne hdual⟩
  intro h j
  rw [eval_normalize,mul_comm (lam h)]
  exact div_ne_zero (he j h) (hne j)

theorem dense_input (hN : 0 < N) (hn : N ≤ B) (hF : 0 < F) (hf : F ≤ A)
    (hd : B*F ≤ N*A)
    (hg : (B:ℤ) - (Int.gcd (B:ℤ) (N:ℤ) : ℤ) ≤ (m:ℤ)*N) :
    realized A B N F m (B*F) := by
  by_cases hp : m < Nat.lcm B A
  · exact dense_input_small hN hn hF hf hd hg hp
  let k := Nat.lcm B A - 1
  have hl := Nat.lcm_pos (show 0<B by omega) (show 0<A by omega)
  have hb := Nat.le_of_dvd hl (Nat.dvd_lcm_left B A)
  have hk : k < Nat.lcm B A := by dsimp [k];omega
  apply raise_realized (k:=k) _ (by omega) (by omega) (by omega)
  apply dense_input_small hN hn hF hf hd _ hk
  have hn' : (Int.gcd (B:ℤ) (N:ℤ) : ℤ) ≠ 0 := by
    intro he
    have hx := Int.gcd_dvd_left (B:ℤ) (N:ℤ)
    rw [he,zero_dvd_iff] at hx
    omega
  have hbk : (B:ℤ)-1 ≤ k := by dsimp [k];omega
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ (N:ℤ) by omega) (Int.natCast_nonneg k)
  omega

/-- Full smaller rank on either side of the exact density gate. -/
theorem full_rank (hN : 0 < N) (hn : N ≤ B) (hF : 0 < F) (hf : F ≤ A)
    (h : (N*A ≤ B*F ∧ (A:ℤ) - (Int.gcd (A:ℤ) (F:ℤ) : ℤ) ≤ (m:ℤ)*F) ∨
         (B*F ≤ N*A ∧ (B:ℤ) - (Int.gcd (B:ℤ) (N:ℤ) : ℤ) ≤ (m:ℤ)*N)) :
    realized A B N F m (min (N*A) (B*F)) := by
  rcases h with ⟨hd,hg⟩|⟨hd,hg⟩
  · rw [min_eq_left hd]
    exact dense_output hN hn hF hf hd hg
  · rw [min_eq_right hd]
    exact dense_input hN hn hF hf hd hg
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- ExactPair -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap
noncomputable section
variable {A B N F G D : ℕ}

theorem rank_range {I J : Type} [Fintype J] (X : Matrix I J ℂ) :
    X.rank = finrank ℂ (range X.mulVecLin) := rfl

theorem full_inj {I J : Type} [Fintype J] (X : Matrix I J ℂ)
    (h : X.rank = Fintype.card J) : Function.Injective X.mulVecLin := by
  rw [rank_range] at h
  have he := finrank_range_add_finrank_ker X.mulVecLin
  rw [h,finrank_pi] at he
  exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

theorem exact_left (U : Matrix (Fin B) (Fin N) ℂ) (hu : U.rank=N) (hb : N+G=B) :
    ∃ M : Matrix (Fin G) (Fin B) ℂ, M.rank = G ∧ ker M.mulVecLin = range U.mulVecLin := by
  let W := range U.mulVecLin
  have hw : finrank ℂ W=N := hu
  have hd : finrank ℂ ((Fin B → ℂ) ⧸ W) = finrank ℂ (Fin G → ℂ) := by
    have hh := W.finrank_quotient_add_finrank
    rw [hw,finrank_pi,Fintype.card_fin] at hh
    rw [finrank_pi,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hd
  let L := e.toLinearMap.comp W.mkQ
  have hL : (toMatrix' L).mulVecLin = L := toLin'_toMatrix' L
  refine ⟨toMatrix' L,?_,?_⟩
  · have hs : Function.Surjective L := by
      intro y
      obtain ⟨x,hx⟩ := W.mkQ_surjective (e.symm y)
      exact ⟨x,(congrArg e hx).trans (e.apply_symm_apply y)⟩
    rw [rank_range,hL,range_eq_top.mpr hs]
    simp
  · rw [hL]
    change ker L = W
    ext v
    rw [mem_ker]
    change e (W.mkQ v) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective,← mem_ker,W.ker_mkQ]

theorem exact_right (Q : Matrix (Fin F) (Fin A) ℂ) (hq : Q.rank=F) (ha : F+D=A) :
    ∃ R : Matrix (Fin A) (Fin D) ℂ, R.rank = D ∧ range R.mulVecLin = ker Q.mulVecLin := by
  let W := ker Q.mulVecLin
  have hd : finrank ℂ (Fin D → ℂ) = finrank ℂ W := by
    have hh := finrank_range_add_finrank_ker Q.mulVecLin
    rw [← rank_range,hq,finrank_pi,Fintype.card_fin] at hh
    rw [finrank_pi,Fintype.card_fin]
    unfold W
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hd
  let L := W.subtype.comp e.toLinearMap
  have hL : (toMatrix' L).mulVecLin = L := toLin'_toMatrix' L
  refine ⟨toMatrix' L,?_,?_⟩
  · rw [rank_range,hL,finrank_range_of_inj (show Function.Injective L from
        W.subtype_injective.comp e.injective),finrank_pi,Fintype.card_fin]
  · rw [hL]
    exact (range_comp_of_range_eq_top W.subtype
      (range_eq_top.mpr (show Function.Surjective e.toLinearMap from e.surjective))).trans
      W.range_subtype

theorem map_dim {I J : Type} [Fintype I] (T : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (hi : Function.Injective T) (W : Submodule ℂ (I → ℂ)) :
    finrank ℂ (W.map T) = finrank ℂ W := by
  have h : range (T.comp W.subtype) = W.map T := by rw [range_comp,W.range_subtype]
  rw [← h]
  exact finrank_range_of_inj (show Function.Injective (T.comp W.subtype) from
    hi.comp W.subtype_injective)
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Annihilate -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Finset
noncomputable section
variable {A B N F G D : ℕ}
variable (U : Matrix (Fin B) (Fin N) ℂ) (Q : Matrix (Fin F) (Fin A) ℂ)
  (M : Matrix (Fin G) (Fin B) ℂ) (R : Matrix (Fin A) (Fin D) ℂ)
  (W : Fin B → Fin A → ℂ)

/-- The polynomial Cauchy map in the original node basis. -/
def phi : Matrix (Fin G × Fin A) (Fin B × Fin D) ℂ :=
  fun gb hd => M gb.1 hd.1 * R gb.2 hd.2 / W hd.1 gb.2

def reduced : Matrix (Fin B × Fin F) (Fin N × Fin A) ℂ :=
  fun hf ij => U hf.1 ij.1 * Q hf.2 ij.2 * W hf.1 ij.2

def down : (Fin B × Fin D → ℂ) →ₗ[ℂ] (Fin B × Fin A → ℂ) where
  toFun x hb := (R *ᵥ fun d => x (hb.1,d)) hb.2 / W hb.1 hb.2
  map_add' x y := by
    funext hb
    simp only [Pi.add_apply]
    rw [show (fun d => x (hb.1,d) + y (hb.1,d)) =
      (fun d => x (hb.1,d)) + fun d => y (hb.1,d) from rfl,mulVec_add,Pi.add_apply,add_div]
  map_smul' t x := by
    funext hb
    change (R *ᵥ (t • fun d => x (hb.1,d))) hb.2 / _ = t * _
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

def up : (Fin N × Fin A → ℂ) →ₗ[ℂ] (Fin B × Fin A → ℂ) where
  toFun z hb := (U *ᵥ fun i => z (i,hb.2)) hb.1
  map_add' x y := by
    funext hb
    exact congrFun (mulVec_add U (fun i => x (i,hb.2)) (fun i => y (i,hb.2))) hb.1
  map_smul' t x := by
    funext hb
    exact congrFun (mulVec_smul U t (fun i => x (i,hb.2))) hb.1

theorem inj_down (hr : R.rank = D) (hw : ∀ h j, W h j ≠ 0) :
    Function.Injective (down (B:=B) R W) := by
  intro x y hxy
  funext hd
  have he : R.mulVecLin (fun d => x (hd.1,d)) = R.mulVecLin (fun d => y (hd.1,d)) := by
    funext b
    exact (div_left_inj' (hw hd.1 b)).mp (congrFun hxy (hd.1,b))
  exact congrFun (full_inj R (by simpa using hr) he) hd.2

theorem inj_up (hu : U.rank = N) : Function.Injective (up (A:=A) U) := by
  intro x y hxy
  funext ij
  have he : U.mulVecLin (fun i => x (i,ij.2)) = U.mulVecLin (fun i => y (i,ij.2)) := by
    funext h
    exact congrFun hxy (h,ij.2)
  exact congrFun (full_inj U (by simpa using hu) he) ij.1

theorem phi_act (x : Fin B × Fin D → ℂ) (g : Fin G) (b : Fin A) :
    (phi M R W *ᵥ x) (g,b) = (M *ᵥ fun h => down R W x (h,b)) g := by
  simp only [mulVec,dotProduct,phi,down,coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro d _
  ring

theorem reduced_act (z : Fin N × Fin A → ℂ) (h : Fin B) (f : Fin F) :
    (reduced U Q W *ᵥ z) (h,f) = (Q *ᵥ fun j => up U z (h,j) * W h j) f := by
  simp only [mulVec,dotProduct,reduced,up,coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- ImageKernel -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap
noncomputable section
variable {A B N F G D : ℕ}
variable (U : Matrix (Fin B) (Fin N) ℂ) (Q : Matrix (Fin F) (Fin A) ℂ)
  (M : Matrix (Fin G) (Fin B) ℂ) (R : Matrix (Fin A) (Fin D) ℂ)
  (W : Fin B → Fin A → ℂ)

theorem ker_phi (x : Fin B × Fin D → ℂ)
    (hm : ker M.mulVecLin = range U.mulVecLin) :
    x ∈ ker (phi M R W).mulVecLin ↔ ∃ z, up U z = down R W x := by
  rw [mem_ker,mulVecLin_apply]
  constructor
  · intro hx
    have h (b : Fin A) : (fun j => down R W x (j,b)) ∈ range U.mulVecLin := by
      rw [← hm,mem_ker,mulVecLin_apply]
      funext g
      exact (phi_act M R W x g b).symm.trans (congrFun hx (g,b))
    choose z hz using h
    refine ⟨fun ij => z ij.2 ij.1,?_⟩
    funext hb
    exact congrFun (hz hb.2) hb.1
  · rintro ⟨z,hz⟩
    funext gb
    rw [phi_act,← hz]
    have he : (fun h => up U z (h,gb.2)) ∈ ker M.mulVecLin := by
      rw [hm]
      exact ⟨fun i => z (i,gb.2),rfl⟩
    exact congrFun (mem_ker.mp he) gb.1

theorem ker_reduced (z : Fin N × Fin A → ℂ)
    (hq : range R.mulVecLin = ker Q.mulVecLin) (hw : ∀ h j, W h j ≠ 0) :
    z ∈ ker (reduced U Q W).mulVecLin ↔ ∃ x, down R W x = up U z := by
  rw [mem_ker,mulVecLin_apply]
  constructor
  · intro hz
    have hh (h : Fin B) : (fun j => up U z (h,j) * W h j) ∈ range R.mulVecLin := by
      rw [hq,mem_ker,mulVecLin_apply]
      funext f
      exact (reduced_act U Q W z h f).symm.trans (congrFun hz (h,f))
    choose x hx using hh
    refine ⟨fun hd => x hd.1 hd.2,?_⟩
    funext hb
    exact (div_eq_iff (hw hb.1 hb.2)).mpr (congrFun (hx hb.1) hb.2)
  · rintro ⟨x,hx⟩
    funext hf
    rw [reduced_act,← hx]
    have he : (fun j => down R W x (hf.1,j) * W hf.1 j) ∈ ker Q.mulVecLin := by
      rw [← hq]
      refine ⟨fun d => x (hf.1,d),?_⟩
      funext j
      exact (div_mul_cancel₀ _ (hw hf.1 j)).symm
    exact congrFun (mem_ker.mp he) hf.2

theorem nullity (hu : U.rank = N) (hr : R.rank = D)
    (hm : ker M.mulVecLin = range U.mulVecLin)
    (hq : range R.mulVecLin = ker Q.mulVecLin) (hw : ∀ h j, W h j ≠ 0) :
    finrank ℂ (ker (phi M R W).mulVecLin) = finrank ℂ (ker (reduced U Q W).mulVecLin) := by
  have h : (ker (phi M R W).mulVecLin).map (down R W) =
      (ker (reduced U Q W).mulVecLin).map (up U) := by
    ext v
    rw [Submodule.mem_map,Submodule.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := (ker_phi U M R W x hm).mp hx
      exact ⟨z,(ker_reduced U Q R W z hq hw).mpr ⟨x,hz.symm⟩,hz⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx⟩ := (ker_reduced U Q R W z hq hw).mp hz
      exact ⟨x,(ker_phi U M R W x hm).mpr ⟨z,hx.symm⟩,hx⟩
  rw [← map_dim (down R W) (inj_down R W hr hw),h,
    map_dim (up U) (inj_up U hu)]

end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Repair -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap

/-- Rank of the actual polynomial-Cauchy matrix from the annihilator.
The argument does not demand genericity, only exact complements and nonzero values. -/
theorem rank_transfer {A B u C G D : ℕ} (U : Matrix (Fin A) (Fin u) ℂ)
    (Q : Matrix (Fin C) (Fin B) ℂ) (M : Matrix (Fin G) (Fin A) ℂ)
    (R : Matrix (Fin B) (Fin D) ℂ) (W : Fin A → Fin B → ℂ)
    (hu : U.rank = u) (hr : R.rank = D)
    (hm : ker M.mulVecLin = range U.mulVecLin)
    (hq : range R.mulVecLin = ker Q.mulVecLin) (hw : ∀ h j, W h j ≠ 0) :
    (phi M R W).rank + u*B = A*D + (reduced U Q W).rank := by
  have hn := nullity U Q M R W hu hr hm hq hw
  have hp := finrank_range_add_finrank_ker (phi M R W).mulVecLin
  have hk := finrank_range_add_finrank_ker (reduced U Q W).mulVecLin
  simp only [← rank_range,finrank_pi,Fintype.card_prod,Fintype.card_fin] at hp hk
  omega

/-- Statement with paper notation: A nodes and B polynomials of degree m. -/
def repaired (A B G D m : ℕ) : Prop :=
    ∃ (lam : Fin A → ℂ) (v : Fin B → ℕ → ℂ)
      (M : Matrix (Fin G) (Fin A) ℂ) (R : Matrix (Fin B) (Fin D) ℂ),
      Function.Injective lam ∧ (∀ h, lam h ^ A = 1) ∧
      (∀ j, v j m = 1) ∧ (∀ h j, poly (v j) m (lam h) ≠ 0) ∧
      M.rank = G ∧ R.rank = D ∧
      (phi M R (fun h j => poly (v j) m (lam h))).rank = min (A*D) (G*B)

theorem from_realized {A B u C G D m : ℕ}
    (ha : u+G=A) (hb : C+D=B)
    (h : realized B A u C m (min (u*B) (A*C))) : repaired A B G D m := by
  obtain ⟨lam,μ,v,E,H,il,_,hl,_,hv,he,hu,hq,hk⟩ := h
  let U := Matrix.of fun h i => lam h ^ (E i).val
  let Q := (Matrix.of fun j f => μ j ^ (H f).val).transpose
  let W := fun h j => poly (v j) m (lam h)
  obtain ⟨M,hm,heM⟩ := exact_left U hu ha
  obtain ⟨R,hr,heR⟩ := exact_right Q ((rank_transpose _).trans hq) hb
  refine ⟨lam,v,M,R,il,hl,hv,he,hm,hr,?_⟩
  have h1 := rank_transfer U Q M R W hu hr heM heR he
  have h2 : (reduced U Q W).rank = min (u*B) (A*C) := hk
  have bal : u*B + G*B = A*C + A*D := by rw [← add_mul,ha,← mul_add,hb]
  change (phi M R W).rank = _
  omega

/-- Two-Fourier density gate, for the original reciprocal evaluation matrix. -/
theorem repair_rank {A B u C G D m : ℕ}
    (ha : u+G=A) (hb : C+D=B) (hu : 0<u) (hc : 0<C)
    (gate : (u*B ≥ A*C ∧ m*u ≥ A-Nat.gcd A u) ∨
            (u*B ≤ A*C ∧ m*C ≥ B-Nat.gcd B C)) :
    repaired A B G D m := by
  apply from_realized ha hb
  apply full_rank hu (by omega) hc (by omega)
  rcases gate with ⟨hd,hg⟩ | ⟨hd,hg⟩
  · refine Or.inr ⟨hd,?_⟩
    have he : Int.gcd (A:ℤ) (u:ℤ) = Nat.gcd A u := rfl
    rw [he,← Nat.cast_mul]
    omega
  · refine Or.inl ⟨hd,?_⟩
    have he : Int.gcd (B:ℤ) (C:ℤ) = Nat.gcd B C := rfl
    rw [he,← Nat.cast_mul]
    omega
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Pencil -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Finset
noncomputable section
variable {n N H F d e : ℕ}

/-- In the notation of the paper the row index is (node, output) and the
column index is (input frequency, input vector). Thus this represents
the transpose-in-storage of ∑ P_j X Uᵀ L^j, on decomposed coordinates. -/
def pencil {I : Type} (lam : I → ℂ) (U : Matrix I (Fin N) ℂ)
    (P : Fin 3 × Fin F → Fin H → ℂ) :
    Matrix (I × Fin F) (Fin N × Fin H) ℂ :=
  fun hf ij => U hf.1 ij.1 * ∑ s : Fin 3, P (s,hf.2) ij.2 * lam hf.1 ^ s.val

def pencils (N n F H : ℕ) : Prop :=
    ∃ (lam : Fin n → ℂ) (U : Matrix (Fin n) (Fin N) ℂ)
      (P : Fin 3 × Fin F → Fin H → ℂ),
      Function.Injective lam ∧ U.rank=N ∧ (pencil lam U P).rank=min (N*H) (n*F)

theorem eval_two (g : ℕ → ℂ) (x : ℂ) :
    poly g 2 x = ∑ s : Fin 3, g s.val * x ^ s.val := by
  unfold poly
  rw [Fin.sum_univ_eq_sum_range (fun s => g s * x^s) 3]

theorem pencil_base (hN : 0<N) (hn : N≤n) (hF : 0<F) (hf : F≤H)
    (h : n ≤ 2*N ∨ H ≤ 2*F) : pencils N n F H := by
  have hg : (N*H ≤ n*F ∧ (H:ℤ) - (Int.gcd (H:ℤ) (F:ℤ) : ℤ) ≤ (2:ℤ)*F) ∨
      (n*F ≤ N*H ∧ (n:ℤ) - (Int.gcd (n:ℤ) (N:ℤ) : ℤ) ≤ (2:ℤ)*N) := by
    rcases le_total (N*H) (n*F) with hd|hd
    · left
      refine ⟨hd,?_⟩
      have hh : H≤2*F := by
        rcases h with h|h
        · apply Nat.le_of_mul_le_mul_left _ hN
          nlinarith [Nat.mul_le_mul_right F h]
        · exact h
      omega
    · right
      refine ⟨hd,?_⟩
      have hh : n≤2*N := by
        rcases h with h|h
        · exact h
        · apply Nat.le_of_mul_le_mul_right _ hF
          nlinarith [Nat.mul_le_mul_left N h]
      omega
  obtain ⟨lam,μ,v,E,J,il,_,_,_,_,_,hu,_,hk⟩ := full_rank (m:=2) hN hn hF hf hg
  let U := Matrix.of fun h i => lam h ^ (E i).val
  let P := fun (sf : Fin 3 × Fin F) (j : Fin H) => μ j ^ (J sf.2).val * v j sf.1.val
  refine ⟨lam,U,P,il,hu,?_⟩
  refine Eq.trans (congrArg Matrix.rank ?_) hk
  ext hf ij
  simp only [pencil,U,P,K,Matrix.of_apply,eval_two,mul_assoc,mul_sum]

/-- Input to the reflected construction. The quadratics are indexed by N.
The Fourier nodes are indexed by F. -/
theorem reflected_data (hd : 0<d) (hd' : d≤N) (he : 0<e) (he' : e≤F)
    (hn : N≤2*d) (hf : F≤2*e) :
    ∃ (U : Matrix (Fin N) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin F) ℂ)
      (a : Fin F → ℂ) (v : Fin N → ℕ → ℂ),
      U.rank=d ∧ Q.rank=e ∧ (∀ i,v i 2=1) ∧
      (reduced U Q (fun i j => poly (v i) 2 (a j))).rank=min (d*F) (N*e) := by
  obtain ⟨a,μ,v,E,J,_,_,_,_,hv,_,hq,hu,hk⟩ := full_rank (m:=2) he he' hd hd'
    (by rcases le_total (e*N) (F*d) with h|h
        · exact Or.inl ⟨h,by omega⟩
        · exact Or.inr ⟨h,by omega⟩)
  let U := Matrix.of fun i k => μ i ^ (J k).val
  let Q := Matrix.of fun t j => a j ^ (E t).val
  refine ⟨U,Q,a,v,hu,(rank_transpose _).trans hq,hv,?_⟩
  let S := K a μ 2 v E J
  have hs : reduced U Q (fun i j => poly (v i) 2 (a j)) =
      S.transpose.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext it kj
    simp only [reduced,S,K,submatrix_apply,transpose_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,U,Q,of_apply]
    ring
  rw [hs,rank_submatrix,rank_transpose]
  unfold S
  rw [hk,mul_comm e,mul_comm F,min_comm]

end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Shift -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Finset
noncomputable section
variable {N F e : ℕ}

/-- A single change of the three coefficient coordinates works simultaneously
for all quadratics. It ensures simple nonzero roots without changing the rank. -/
theorem split_shift (v : Fin N → ℕ → ℂ) :
    ∃ (c : ℂ) (x y : Fin N → ℂ), ∀ i,
       x i ≠ y i ∧ x i*y i = v i 0+c ∧ x i+y i = -v i 1 ∧ v i 0+c ≠ 0 := by
  let bad : Fin N ⊕ Fin N → ℂ :=
    Sum.elim (fun i => -(v i 0)) (fun i => (v i 1)^2/4-v i 0)
  obtain ⟨c,hc⟩ := (Set.finite_range bad).exists_notMem
  have hs (i : Fin N) : (v i 1)^2-4*(v i 0+c) ≠ 0 := by
    intro h
    apply hc
    refine ⟨.inr i,?_⟩
    change (v i 1)^2/4-v i 0=c
    linear_combination h / 4
  choose t ht using fun i : Fin N =>
    IsAlgClosed.exists_pow_nat_eq ((v i 1)^2-4*(v i 0+c)) (show 0<2 by decide)
  refine ⟨c,fun i => (-v i 1+t i)/2,fun i => (-v i 1-t i)/2,?_⟩
  intro i
  dsimp
  refine ⟨?_,?_,by ring,?_⟩
  · intro h
    have hz : t i = 0 := by linear_combination h
    exact hs i ((ht i).symm.trans (by rw [hz];ring))
  · linear_combination -(ht i) / 4
  · intro h
    apply hc
    refine ⟨.inl i,?_⟩
    change -v i 0=c
    linear_combination -h

theorem recover (x y a b z : ℂ) (hne : x≠y)
    (hx : a+b*x+z*x^2=0) (hy : a+b*y+z*y^2=0) :
    a=x*y*z ∧ b= -(x+y)*z := by
  have hb : b= -(x+y)*z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hx-hy
  exact ⟨by rw [hb] at hx;linear_combination hx,hb⟩

def annihilator (Q : Matrix (Fin e) (Fin F) ℂ) (a : Fin F → ℂ) (c : ℂ) :
    Matrix (Fin e) (Fin 3 × Fin F) ℂ :=
  fun t sj => Q t sj.2 * (a sj.2 ^ sj.1.val - if sj.1=2 then c else 0)

theorem annihilator_rank (Q : Matrix (Fin e) (Fin F) ℂ) (a : Fin F → ℂ) (c : ℂ)
    (hq : Q.rank=e) : (annihilator Q a c).rank=e := by
  have hm := rank_submatrix_le (annihilator Q a c) id (fun j : Fin F => (0,j))
  have he : (annihilator Q a c).submatrix id (fun j : Fin F => (0,j))=Q := by
    ext t j
    simp [annihilator]
  rw [he,hq] at hm
  exact Nat.le_antisymm ((rank_le_card_height _).trans_eq (Fintype.card_fin _)) hm

end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Stack -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Finset
noncomputable section
variable {N G F H d e : ℕ}

theorem stack_basis (Q : Matrix (Fin e) (Fin F) ℂ) (a : Fin F → ℂ) (c : ℂ)
    (hq : Q.rank=e) (he : e+H=3*F) :
    ∃ T : Matrix (Fin 3 × Fin F) (Fin H) ℂ, Function.Injective T.mulVecLin ∧
      ∀ v, annihilator Q a c *ᵥ (T *ᵥ v) = 0 := by
  let W := ker (annihilator Q a c).mulVecLin
  have hd : finrank ℂ (Fin H → ℂ) = finrank ℂ W := by
    have hh := finrank_range_add_finrank_ker (annihilator Q a c).mulVecLin
    rw [← rank_range,annihilator_rank Q a c hq,finrank_pi,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin] at hh
    rw [finrank_pi,Fintype.card_fin]
    unfold W
    omega
  let E := LinearEquiv.ofFinrankEq _ _ hd
  let L := W.subtype.comp E.toLinearMap
  have hL : (toMatrix' L).mulVecLin = L := toLin'_toMatrix' L
  refine ⟨toMatrix' L,?_,?_⟩
  · rw [hL]
    exact W.subtype_injective.comp E.injective
  · intro v
    change (toMatrix' L).mulVecLin v ∈ W
    rw [hL]
    exact (E v).property

def coords (T : Matrix (Fin 3 × Fin F) (Fin H) ℂ)
    (X : Fin N × Fin H → ℂ) (i : Fin N) (j : Fin F) (s : Fin 3) : ℂ :=
  (T *ᵥ fun k => X (i,k)) (s,j)

def lead (T : Matrix (Fin 3 × Fin F) (Fin H) ℂ) :
    (Fin N × Fin H → ℂ) →ₗ[ℂ] (Fin N × Fin F → ℂ) where
  toFun X ij := coords T X ij.1 ij.2 2
  map_add' x y := by
    funext ij
    exact congrFun (mulVec_add T (fun k => x (ij.1,k)) (fun k => y (ij.1,k))) (2,ij.2)
  map_smul' t x := by
    funext ij
    exact congrFun (mulVec_smul T t (fun k => x (ij.1,k))) (2,ij.2)

theorem pencil_action {I : Type} (l : I → ℂ) (U : Matrix I (Fin N) ℂ)
    (T : Matrix (Fin 3 × Fin F) (Fin H) ℂ) (X : Fin N × Fin H → ℂ)
    (h : I) (j : Fin F) :
    (pencil l U T *ᵥ X) (h,j) = ∑ i, U h i *
      (coords T X i j 0 + coords T X i j 1 * l h + coords T X i j 2 * l h ^ 2) := by
  simp only [pencil,mulVec,dotProduct,Fintype.sum_prod_type,coords,Fin.sum_univ_three,
    Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,pow_zero,pow_one,mul_one]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem annihilator_action (Q : Matrix (Fin e) (Fin F) ℂ) (a : Fin F → ℂ) (c : ℂ)
    (T : Matrix (Fin 3 × Fin F) (Fin H) ℂ) (X : Fin N × Fin H → ℂ)
    (i : Fin N) (t : Fin e) :
    (annihilator Q a c *ᵥ (T *ᵥ fun k => X (i,k))) t =
      ∑ j, Q t j * (coords T X i j 0 + coords T X i j 1 * a j +
          coords T X i j 2 * ((a j)^2 - c)) := by
  simp [annihilator,mulVec,dotProduct,Fintype.sum_prod_type,coords,Fin.sum_univ_three,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Probe -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Finset
noncomputable section
variable {N G F H d e : ℕ}
abbrev Index (N G : ℕ) := Fin N ⊕ Fin N ⊕ Fin G

def testNodes (x y : Fin N → ℂ) : Index N G → ℂ :=
  Sum.elim x (Sum.elim y fun _ => 0)

def testRows (M : Matrix (Fin G) (Fin N) ℂ) (b : Fin N → ℂ) :
    Matrix (Index N G) (Fin N) ℂ :=
  Sum.elim (fun i k => if i=k then 1 else 0)
    (Sum.elim (fun i k => if i=k then 1 else 0) fun h k => M h k / b k)

theorem test_rank (M : Matrix (Fin G) (Fin N) ℂ) (b : Fin N → ℂ) :
    (testRows M b).rank=N := by
  have h : (testRows M b).rank=Fintype.card (Fin N) := by
    apply full_cols
    intro t ht
    funext i
    simpa [testRows,mulVec,dotProduct,ite_mul] using congrFun ht (.inl i)
  simpa using h

variable (M : Matrix (Fin G) (Fin N) ℂ) (x y b : Fin N → ℂ)
    (T : Matrix (Fin 3 × Fin F) (Fin H) ℂ)
    (X : Fin N × Fin H → ℂ)

def probe := pencil (testNodes x y) (testRows M b) T

theorem two_tests (hx : X ∈ ker (probe M x y b T).mulVecLin)
    (hne : ∀ i,x i ≠ y i) (i : Fin N) (j : Fin F) :
    coords T X i j 0 = x i*y i*coords T X i j 2 ∧
    coords T X i j 1 = -(x i+y i)*coords T X i j 2 := by
  rw [mem_ker,mulVecLin_apply] at hx
  unfold probe at hx
  apply recover _ _ _ _ _ (hne i)
  · have h := congrFun hx (.inl i,j)
    rw [pencil_action] at h
    simpa [testRows,testNodes,ite_mul] using h
  · have h := congrFun hx (.inr (.inl i),j)
    rw [pencil_action] at h
    simpa [testRows,testNodes,ite_mul] using h

theorem lead_inj (hne : ∀ i,x i ≠ y i) (hi : Function.Injective T.mulVecLin) :
    Function.Injective ((lead T).comp (ker (probe M x y b T).mulVecLin).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  apply Subtype.ext
  funext ik
  have hz (j : Fin F) : coords T w.val ik.1 j 2 = 0 := congrFun hw (ik.1,j)
  have he : T.mulVecLin (fun k => w.val (ik.1,k))=T.mulVecLin 0 := by
    rw [map_zero]
    funext sj
    rcases sj with ⟨s,j⟩
    obtain ⟨h0,h1⟩ := two_tests M x y b T w.val w.property hne ik.1 j
    change coords T w.val ik.1 j s = 0
    have ht : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases ht with rfl|rfl|rfl
    · rw [h0,hz,mul_zero]
    · rw [h1,hz,mul_zero]
    · exact hz j
  exact congrFun (hi he) ik.2

theorem last_test (hx : X ∈ ker (probe M x y b T).mulVecLin)
    (hne : ∀ i,x i≠y i) (hp : ∀ i,x i*y i=b i) (hb : ∀ i,b i≠0) (j : Fin F) :
    (fun i => lead T X (i,j)) ∈ ker M.mulVecLin := by
  rw [mem_ker,mulVecLin_apply]
  funext h
  have hh := congrFun (mem_ker.mp hx) (.inr (.inr h),j)
  rw [mulVecLin_apply,probe,pencil_action] at hh
  simp [testRows,testNodes] at hh
  refine Eq.trans ?_ hh
  change (∑ i,M h i * coords T X i j 2) = _
  apply sum_congr rfl
  intro i _
  rw [(two_tests M x y b T X hx hne i j).1,hp,← mul_assoc,div_mul_cancel₀ _ (hb i)]
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Reflected -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Finset
noncomputable section
variable {N G F H d e : ℕ}
variable (M : Matrix (Fin G) (Fin N) ℂ) (x y : Fin N → ℂ)
  (v : Fin N → ℕ → ℂ) (c : ℂ) (U : Matrix (Fin N) (Fin d) ℂ)
  (Q : Matrix (Fin e) (Fin F) ℂ) (a : Fin F → ℂ)
  (T : Matrix (Fin 3 × Fin F) (Fin H) ℂ)

theorem lead_image (hv : ∀ i,v i 2=1)
    (hs : ∀ i,x i≠y i ∧ x i*y i=v i 0+c ∧ x i+y i= -v i 1 ∧ v i 0+c≠0)
    (hm : ker M.mulVecLin=range U.mulVecLin)
    (ht : ∀ z, annihilator Q a c *ᵥ (T *ᵥ z) = 0) :
    range ((lead T).comp (ker (probe M x y (fun i => v i 0+c) T).mulVecLin).subtype)
      ≤ (ker (reduced U Q (fun i j => poly (v i) 2 (a j))).mulVecLin).map (up U) := by
  let b := fun i => v i 0+c
  have hne (i) := (hs i).1
  rintro _ ⟨⟨X,hx⟩,rfl⟩
  have hl (j : Fin F) : (fun i => lead T X (i,j)) ∈ range U.mulVecLin := by
    rw [← hm]
    exact last_test M x y b T X hx hne (fun i => (hs i).2.1) (fun i => (hs i).2.2.2) j
  choose z hz using hl
  let Z := fun kj : Fin d × Fin F => z kj.2 kj.1
  have he : up U Z = lead T X := by
    funext ij
    exact congrFun (hz ij.2) ij.1
  refine ⟨Z,?_,he⟩
  change Z ∈ ker (reduced U Q (fun i j => poly (v i) 2 (a j))).mulVecLin
  rw [mem_ker,mulVecLin_apply]
  funext it
  rw [reduced_act,he]
  have h := congrFun (ht (fun k => X (it.1,k))) it.2
  rw [annihilator_action Q a c T X it.1 it.2] at h
  refine Eq.trans ?_ h
  change (∑ j, Q it.2 j * (coords T X it.1 j 2 * poly (v it.1) 2 (a j))) = _
  apply sum_congr rfl
  intro j _
  obtain ⟨h0,h1⟩ := two_tests M x y b T X hx hne it.1 j
  rw [h0,h1,(hs it.1).2.1,(hs it.1).2.2.1,eval_two,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,hv]
  ring

theorem reflected_bound (hv : ∀ i,v i 2=1)
    (hs : ∀ i,x i≠y i ∧ x i*y i=v i 0+c ∧ x i+y i= -v i 1 ∧ v i 0+c≠0)
    (hm : ker M.mulVecLin=range U.mulVecLin) (hi : Function.Injective T.mulVecLin)
    (ht : ∀ z, annihilator Q a c *ᵥ (T *ᵥ z) = 0)
    (hk : (reduced U Q (fun i j => poly (v i) 2 (a j))).rank=min (d*F) (N*e))
    (hd : d+G=N) (he : e+H=3*F) :
    (probe M x y (fun i => v i 0+c) T).rank=min (N*H) ((N+(N+G))*F) := by
  let b := fun i => v i 0+c
  let P := probe M x y b T
  let S := reduced U Q (fun i j => poly (v i) 2 (a j))
  have hb := Submodule.finrank_mono (lead_image M x y v c U Q a T hv hs hm ht)
  rw [finrank_range_of_inj (lead_inj M x y b T (fun i => (hs i).1) hi)] at hb
  have hn : finrank ℂ (ker P.mulVecLin) ≤ finrank ℂ (ker S.mulVecLin) :=
    hb.trans (Submodule.finrank_map_le _ _)
  have h₁ := finrank_range_add_finrank_ker P.mulVecLin
  have h₂ := finrank_range_add_finrank_ker S.mulVecLin
  simp only [← rank_range,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h₁ h₂
  have hp := rank_le_card_height P
  simp only [Index,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at hp
  have heq : N*H+N*e = (N+(N+G))*F+d*F := by
    nlinarith [congrArg (fun z => z*F) hd,congrArg (fun z => N*z) he]
  change S.rank = _ at hk
  change P.rank = _
  omega
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Retain -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Polynomial
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def atPoint (S : Matrix I J ℂ[X]) (z : ℂ) := S.map (evalRingHom z)

theorem right_minor (S : Matrix I J ℂ[X]) (h : (atPoint S 0).rank=Fintype.card I) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ z, p.eval z ≠ 0 → (atPoint S z).rank=Fintype.card I := by
  classical
  have hs : Function.Surjective (atPoint S 0).mulVecLin := by
    rw [← range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (h.trans (finrank_pi ℂ).symm)
  obtain ⟨R,hr⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective (atPoint S 0).mulVec from hs)
  let p := (S * R.map C).det
  have he (z : ℂ) : p.eval z = (atPoint S z * R).det := by
    change evalRingHom z _ = _
    have hR : (R.map C).map (evalRingHom z)=R := by
      ext i j
      simp
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hR]
    rfl
  refine ⟨p,?_,?_⟩
  · intro h0
    have he' := he 0
    rw [h0,eval_zero,hr,det_one] at he'
    exact zero_ne_one he'
  · intro z hz
    rw [he] at hz
    exact le_antisymm (rank_le_card_height _)
      ((rank_of_det_ne_zero hz).symm.le.trans (rank_mul_le_left _ _))

theorem keep_minor (S : Matrix I J ℂ[X])
    (h : (atPoint S 0).rank=min (Fintype.card J) (Fintype.card I)) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ z, p.eval z ≠ 0 →
      (atPoint S z).rank=min (Fintype.card J) (Fintype.card I) := by
  rcases le_total (Fintype.card I) (Fintype.card J) with hd|hd
  · rw [min_eq_right hd] at h ⊢
    exact right_minor S h
  rw [min_eq_left hd] at h ⊢
  have ht (z) : (atPoint S.transpose z).rank=(atPoint S z).rank :=
    rank_transpose (atPoint S z)
  obtain ⟨p,hp,hz⟩ := right_minor S.transpose ((ht 0).trans h)
  exact ⟨p,hp,fun z he => (ht z).symm.trans (hz z he)⟩

theorem separate {n : ℕ} (u : Fin n → ℂ) (p : ℂ[X]) (hp : p≠0) :
    ∃ z : ℂ,p.eval z ≠ 0 ∧ Function.Injective (fun i => u i + i.val*z) := by
  let bad := fun ij : Fin n × Fin n =>
    (u ij.2-u ij.1)/((ij.1.val:ℂ)-ij.2.val)
  obtain ⟨z,hz⟩ := ((p.roots.toFinset.finite_toSet).union (Set.finite_range bad)).exists_notMem
  refine ⟨z,?_,?_⟩
  · intro he
    exact hz (.inl (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)))
  · intro i j h
    by_contra hne
    apply hz
    right
    refine ⟨(i,j),?_⟩
    have hn : (i.val:ℂ)≠j.val := by exact_mod_cast (Fin.val_ne_of_ne hne)
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    dsimp at h ⊢
    linear_combination -h

end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Three -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Polynomial
noncomputable section
variable {N n F H : ℕ}

theorem distinct_test (l : Fin n → ℂ) (U : Matrix (Fin n) (Fin N) ℂ)
    (P : Fin 3 × Fin F → Fin H → ℂ)
    (hu : U.rank=N) (hp : (pencil l U P).rank=min (N*H) (n*F)) : pencils N n F H := by
  let S : Matrix (Fin n × Fin F) (Fin N × Fin H) ℂ[X] := fun hf ij =>
    C (U hf.1 ij.1) * ∑ s : Fin 3, C (P (s,hf.2) ij.2) *
      (C (l hf.1) + C (hf.1.val:ℂ) * X) ^ s.val
  have he (z : ℂ) : atPoint S z = pencil (fun h => l h + h.val*z) U P := by
    ext hf ij
    change (S hf ij).eval z = _
    simp only [S,pencil,eval_mul,eval_finsetSum,eval_add,eval_C,eval_pow,eval_X]
  have h0 : (atPoint S 0).rank = min (Fintype.card (Fin N × Fin H))
      (Fintype.card (Fin n × Fin F)) := by
    simpa only [he,mul_zero,add_zero,Fintype.card_prod,Fintype.card_fin] using hp
  obtain ⟨p,hne,hp'⟩ := keep_minor S h0
  obtain ⟨z,hz,hi⟩ := separate l p hne
  exact ⟨_,U,P,hi,hu,by simpa only [he,Fintype.card_prod,Fintype.card_fin] using hp' z hz⟩

theorem pencil_reflect (hn : 2*N<n) (hf : 2*F<H)
    (hn' : 2*n≤5*N) (hf' : 2*H≤5*F) : pencils N n F H := by
  let d := 3*N-n
  let e := 3*F-H
  let G := n-2*N
  have hd : d+G=N := by omega
  have hE : e+H=3*F := by omega
  obtain ⟨U,Q,a,v,hu,hq,hv,hk⟩ := reflected_data (d:=d) (N:=N) (e:=e) (F:=F)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c,x,y,hs⟩ := split_shift v
  obtain ⟨M,_,hm⟩ := exact_left U hu hd
  obtain ⟨T,hi,ht⟩ := stack_basis Q a c hq hE
  have hb := reflected_bound M x y v c U Q a T hv hs hm hi ht hk hd hE
  let R := testRows M (fun i => v i 0+c)
  let l := testNodes (G:=G) x y
  have hc : Fintype.card (Index N G)=n := by
    simp only [Index,Fintype.card_sum,Fintype.card_fin]
    omega
  let σ := (Fintype.equivFinOfCardEq hc).symm
  apply distinct_test (l ∘ σ) (R.submatrix σ (Equiv.refl _)) T
  · rw [rank_submatrix]
    exact test_rank _ _
  · have he : pencil (l ∘ σ) (R.submatrix σ (Equiv.refl _)) T =
        (pencil l R T).submatrix (σ.prodCongr (Equiv.refl _)) (Equiv.refl _) := rfl
    rw [he,rank_submatrix]
    rw [show N+(N+G)=n from by omega] at hb
    exact hb

/-- Structured three-product theorem from §2.1 of the unbalanced-chain argument. -/
theorem structured_three (hN : 0<N) (hn : N≤n) (hF : 0<F) (hf : F≤H)
    (hn' : 2*n≤5*N) (hf' : 2*H≤5*F) : pencils N n F H := by
  by_cases hg : n≤2*N ∨ H≤2*F
  · exact pencil_base hN hn hF hf hg
  · exact pencil_reflect (by omega) (by omega) hn' hf'
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Joint -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Polynomial Set
noncomputable section
variable {n N F H : ℕ}

def line (x y t : ℂ) := x + (y-x)*t

theorem reverse_line (x y t : ℂ) : line x y t = line y x (1-t) := by
  unfold line
  ring

def goodOn {I J : Type} [Fintype I] [Fintype J] (A : ℂ → Matrix I J ℂ) : Prop :=
  {t | (A t).rank ≠ min (Fintype.card J) (Fintype.card I)}.Finite

theorem regularOn {I J : Type} [Fintype I] [Fintype J] (A : ℂ → Matrix I J ℂ)
    (S : Matrix I J ℂ[X]) (h : ∀ t,atPoint S t=A t)
    (hr : (A 0).rank=min (Fintype.card J) (Fintype.card I)) : goodOn A := by
  obtain ⟨p,hp,hn⟩ := keep_minor S (by rw [h];exact hr)
  refine p.roots.toFinset.finite_toSet.subset ?_
  intro t ht
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hp).mpr
  by_contra hz
  have he := hn t hz
  rw [h] at he
  exact ht he

structure Params (n N F H : ℕ) where
  l : Fin n → ℂ
  U : Matrix (Fin n) (Fin N) ℂ
  P : Fin 3 × Fin F → Fin H → ℂ

def mix (p q : Params n N F H) (t : ℂ) : Params n N F H :=
  ⟨fun i => line (p.l i) (q.l i) t,fun i j => line (p.U i j) (q.U i j) t,
    fun i j => line (p.P i j) (q.P i j) t⟩

theorem mix_zero (p q : Params n N F H) : mix p q 0=p := by simp [mix,line]
theorem mix_rev (p q : Params n N F H) (t : ℂ) : mix p q t=mix q p (1-t) := by
  unfold mix
  simp only [← reverse_line]

def generic (P : Params n N F H → Prop) := ∃ p, P p ∧
  ∀ x y, P x → {t | ¬ P (mix x y t)}.Finite

theorem both {P R : Params n N F H → Prop} (hp : generic P) (hr : generic R) :
    generic (fun x => P x ∧ R x) := by
  obtain ⟨p,hp,up⟩ := hp
  obtain ⟨r,hr,ur⟩ := hr
  have hc := (up p r hp).union ((ur r p hr).image fun t : ℂ => 1-t)
  obtain ⟨t,ht⟩ := hc.exists_notMem
  refine ⟨mix p r t,⟨?_,?_⟩,?_⟩
  · by_contra h
    exact ht (.inl h)
  · rw [mix_rev]
    by_contra h
    exact ht (.inr ⟨1-t,h,by ring⟩)
  · intro x y h
    refine ((up x y h.1).union (ur x y h.2)).subset ?_
    intro z hz
    by_contra hh
    exact hz ⟨by by_contra h;exact hh (.inl h),by by_contra h;exact hh (.inr h)⟩

def linPoly (x y : ℂ) := C x + C (y-x)*X

theorem lin_eval (x y t : ℂ) : (linPoly x y).eval t = line x y t := by
  simp [linPoly,line]

def outer (p : Params n N F H) : Prop :=
  (pencil p.l p.U p.P).rank=min (N*H) (n*F)

theorem outer_generic (h : pencils N n F H) : generic (outer (n:=n) (N:=N) (F:=F) (H:=H)) := by
  obtain ⟨l,U,P,_,_,hp⟩ := h
  refine ⟨⟨l,U,P⟩,hp,?_⟩
  intro p q h
  let S : Matrix (Fin n × Fin F) (Fin N × Fin H) ℂ[X] := fun hf ij =>
    linPoly (p.U hf.1 ij.1) (q.U hf.1 ij.1) * ∑ s : Fin 3,
    linPoly (p.P (s,hf.2) ij.2) (q.P (s,hf.2) ij.2) *
      linPoly (p.l hf.1) (q.l hf.1) ^ s.val
  let A := fun t => pencil (mix p q t).l (mix p q t).U (mix p q t).P
  have he (t) : atPoint S t=A t := by
    ext hf ij
    change (S hf ij).eval t = _
    simp only [S,A,pencil,mix,eval_mul,eval_finsetSum,lin_eval,eval_pow]
  have hr : (A 0).rank = min (Fintype.card (Fin N × Fin H))
      (Fintype.card (Fin n × Fin F)) := by
    simp only [A,mix_zero,Fintype.card_prod,Fintype.card_fin]
    exact h
  simpa only [goodOn,A,Fintype.card_prod,Fintype.card_fin,outer] using regularOn A S he hr
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- JointGate -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Polynomial Set
noncomputable section
variable {n N F H : ℕ}

def restrictP (p : Params n N F (H+1)) : Params n N F H :=
  ⟨p.l,p.U,fun i j => p.P i j.castSucc⟩

theorem restricted_generic (h : pencils N n F H) :
    generic (fun p : Params n N F (H+1) => outer (restrictP p)) := by
  obtain ⟨p,hp,hg⟩ := outer_generic h
  let q : Params n N F (H+1) := ⟨p.l,p.U,fun i => Fin.lastCases 0 (p.P i)⟩
  have hr : restrictP q=p := by simp [q,restrictP]
  refine ⟨q,show outer (restrictP q) from by rw [hr]; exact hp,?_⟩
  intro x y hx
  exact hg (restrictP x) (restrictP y) hx

theorem full_factor (h : pencils N n F H) (hn : N≤n) :
    generic (fun p : Params n N F H => p.U.rank=N) := by
  obtain ⟨l,U,P,_,hu,_⟩ := h
  refine ⟨⟨l,U,P⟩,hu,?_⟩
  intro p q h
  let S : Matrix (Fin n) (Fin N) ℂ[X] := fun i j => linPoly (p.U i j) (q.U i j)
  have he (z) : atPoint S z = (mix p q z).U := by
    ext i j
    exact lin_eval _ _ _
  have hr : (mix p q 0).U.rank = min (Fintype.card (Fin N)) (Fintype.card (Fin n)) := by
    rw [mix_zero,Fintype.card_fin,Fintype.card_fin,min_eq_left hn,h]
  simpa only [goodOn,Fintype.card_fin,min_eq_left hn] using
    regularOn (fun t => (mix p q t).U) S he hr

def leading (p : Params n N F H) : Matrix (Fin F) (Fin H) ℂ :=
  fun i j => p.P (2,i) j

theorem full_lead (hf : F≤H) :
    generic (fun p : Params n N F H => (leading p).rank=F) := by
  let q : Params n N F H := ⟨0,0,fun si j => if si.2.castLE hf = j then 1 else 0⟩
  have heq : (leading q).submatrix id (Fin.castLE hf) = 1 := by
    ext i j
    simp [leading,q,Matrix.one_apply,Fin.ext_iff]
  have hh := rank_submatrix_le (leading q) id (Fin.castLE hf)
  rw [heq,rank_one,Fintype.card_fin] at hh
  refine ⟨q,le_antisymm ((rank_le_card_height _).trans_eq (Fintype.card_fin _)) hh,?_⟩
  intro p u h
  let S : Matrix (Fin F) (Fin H) ℂ[X] := fun i j =>
    linPoly (leading p i j) (leading u i j)
  have he (z) : atPoint S z = leading (mix p u z) := by
    ext i j
    exact lin_eval _ _ _
  have hr : (leading (mix p u 0)).rank = min (Fintype.card (Fin H)) (Fintype.card (Fin F)) := by
    rw [mix_zero,Fintype.card_fin,Fintype.card_fin,min_eq_right hf,h]
  simpa only [goodOn,Fintype.card_fin,min_eq_right hf] using
    regularOn (fun t => leading (mix p u t)) S he hr

theorem nodes_generic (n N F H : ℕ) :
    generic (fun p : Params n N F H => Function.Injective p.l) := by
  refine ⟨⟨fun i => (i.val:ℂ),0,0⟩,?_,?_⟩
  · intro i j hij
    exact Fin.ext (Nat.cast_injective (R:=ℂ) hij)
  intro p q hi
  let b := fun ij : Fin n × Fin n => (p.l ij.2-p.l ij.1) /
    ((q.l ij.1-p.l ij.1)-(q.l ij.2-p.l ij.2))
  apply (Set.finite_range b).subset
  intro z hz
  change ¬Function.Injective (mix p q z).l at hz
  unfold Function.Injective at hz
  push Not at hz
  obtain ⟨i,j,hij,hne⟩ := hz
  simp only [mix,line] at hij
  have h : (q.l i-p.l i)-(q.l j-p.l j) ≠ 0 := by
    intro he
    apply hne
    apply hi
    linear_combination hij - z*he
  refine ⟨(i,j),?_⟩
  apply (div_eq_iff h).mpr
  linear_combination -hij

theorem joint_rank (hN : 0<N) (hn : N≤n) (hF : 0<F) (hf : F≤H)
    (hn' : 2*n≤5*N) (hf' : 2*(H+1)≤5*F) :
    ∃ p : Params n N F (H+1), Function.Injective p.l ∧ p.U.rank=N ∧
      (leading p).rank=F ∧ outer p ∧ outer (restrictP p) := by
  have h := structured_three hN hn hF (show F≤H+1 by omega) hn' hf'
  have hs := structured_three hN hn hF hf hn' (by omega)
  obtain ⟨p,hp,_⟩ := both (nodes_generic n N F (H+1))
    (both (full_factor h hn) (both (full_lead (by omega : F≤H+1))
      (both (outer_generic h) (restricted_generic hs))))
  exact ⟨p,hp⟩
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Contraction -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Finset
noncomputable section
variable {n N F H : ℕ}

def equations (p : Params n N F H) := (pencil p.l p.U p.P).mulVecLin

def contract (p : Params n N F (H+1)) :
    ker (equations p) →ₗ[ℂ] (Fin N → ℂ) where
  toFun x i := x.val (i,Fin.last H)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trimRows (p : Params n N F (H+1)) :
    ker (contract p) →ₗ[ℂ] (Fin N × Fin H → ℂ) where
  toFun x ij := x.val.val (ij.1,ij.2.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trim_inj (p : Params n N F (H+1)) : Function.Injective (trimRows p) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext ij
  rcases ij with ⟨i,j⟩
  induction j using Fin.lastCases with
  | last =>
    exact (congrFun (mem_ker.mp x.property) i).trans (congrFun (mem_ker.mp y.property) i).symm
  | cast j => exact congrFun h (i,j)

def extendZero (z : Fin N × Fin H → ℂ) : Fin N × Fin (H+1) → ℂ :=
  fun ij => Fin.lastCases 0 (fun j => z (ij.1,j)) ij.2

theorem action_trim (p : Params n N F (H+1)) (x : Fin N × Fin (H+1) → ℂ)
    (hx : ∀ i, x (i,Fin.last H)=0) :
    equations p x = equations (restrictP p) (fun ij => x (ij.1,ij.2.castSucc)) := by
  funext hf
  simp only [equations,mulVecLin_apply,mulVec,dotProduct,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc,hx,mul_zero,add_zero]
  rfl

theorem trim_range (p : Params n N F (H+1)) :
    range (trimRows p)=ker (equations (restrictP p)) := by
  ext z
  rw [mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    exact (action_trim p x.val.val (congrFun (mem_ker.mp x.property))).symm.trans
      (mem_ker.mp x.val.property)
  · intro hz
    let v := extendZero z
    have h (i) : v (i,Fin.last H)=0 := by simp [v,extendZero]
    have ht : (fun ij : Fin N × Fin H => v (ij.1,ij.2.castSucc)) = z := by
      funext ij
      simp [v,extendZero]
    have hv : v ∈ ker (equations p) := by rw [mem_ker,action_trim _ _ h,ht,hz]
    refine ⟨⟨⟨v,hv⟩,mem_ker.mpr ?_⟩,ht⟩
    exact funext h

theorem nullity_outer (p : Params n N F H) (h : outer p) :
    finrank ℂ (ker (equations p))=N*H-n*F := by
  have he := finrank_range_add_finrank_ker (equations p)
  unfold equations at *
  rw [← rank_range,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  unfold outer at h
  omega

theorem contraction_dim (p : Params n N F (H+1)) (h : outer p) (hr : outer (restrictP p)) :
    finrank ℂ (range (contract p)) = min (N*(H+1)-n*F) N := by
  have hc := finrank_range_add_finrank_ker (contract p)
  rw [← finrank_range_of_inj (trim_inj p),trim_range,nullity_outer _ hr,
    nullity_outer _ h,Nat.mul_add,Nat.mul_one] at hc
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem transverse (hN : 0<N) (hn : N≤n) (hF : 0<F) (hf : F≤H)
    (hn' : 2*n≤5*N) (hf' : 2*(H+1)≤5*F) :
    ∃ p : Params n N F (H+1), Function.Injective p.l ∧ p.U.rank=N ∧
      (leading p).rank=F ∧ outer p ∧ outer (restrictP p) ∧
      finrank ℂ (range (contract p)) = min (N*(H+1)-n*F) N := by
  obtain ⟨p,hi,hu,hl,h,hr⟩ := joint_rank hN hn hF hf hn' hf'
  exact ⟨p,hi,hu,hl,h,hr,contraction_dim p h hr⟩
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Combined -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Finset
noncomputable section
variable {n N F H d k : ℕ}

/-- The unconstrained long equations on V₀, before solving the short equations. -/
def longRows (p : Params n N F H) :
    Matrix (Fin n × Fin F) (Fin n × Fin H) ℂ :=
  fun hf ij => if hf.1=ij.1 then ∑ s : Fin 3,p.P (s,hf.2) ij.2*p.l hf.1^s.val else 0

theorem along_short (p : Params n N F H) (z : Fin N × Fin H → ℂ) :
    longRows p *ᵥ (up p.U z) = (pencil p.l p.U p.P) *ᵥ z := by
  funext hf
  simp only [longRows,mulVec,dotProduct,Fintype.sum_prod_type,pencil,ite_mul,zero_mul]
  simp_rw [← Finset.ite_sum_zero]
  rw [Finset.sum_ite_eq,if_pos (mem_univ _)]
  rw [sum_comm (f:=fun i j => p.U hf.1 i * (∑ s : Fin 3,p.P (s,hf.2) j*p.l hf.1^s.val) *
    z (i,j))]
  apply sum_congr rfl
  intro j _
  change _ * (∑ i,p.U hf.1 i*z (i,j)) = _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def stacked (p : Params n N F H) (M : Matrix (Fin d) (Fin n) ℂ)
    (L : (Fin n × Fin H → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ)) :
    ((Fin n × Fin H → ℂ) × (Fin n × Fin k → ℂ)) →ₗ[ℂ]
      ((Fin d × Fin H → ℂ) × (Fin n × Fin F → ℂ) × (Fin n × Fin k → ℂ)) where
  toFun x := (up M x.1, (longRows p).mulVecLin x.1, L x.1 + x.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
    congr 2
    abel
  map_smul' t x := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Prod.smul_mk,smul_add,RingHom.id_apply]

def graphUp (p : Params n N F H)
    (L : (Fin n × Fin H → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ)) :=
  (up (A:=H) p.U).prod (-(L.comp (up p.U)))

theorem graph_inj (p : Params n N F H)
    (L : (Fin n × Fin H → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ)) (hp : p.U.rank=N) :
    Function.Injective (graphUp p L) := by
  intro z w h
  exact inj_up p.U hp (congrArg Prod.fst h)

theorem graph_kernel (p : Params n N F H) (M : Matrix (Fin d) (Fin n) ℂ)
    (L : (Fin n × Fin H → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ))
    (he : ker M.mulVecLin=range p.U.mulVecLin) :
    ker (stacked p M L) = (ker (pencil p.l p.U p.P).mulVecLin).map (graphUp p L) := by
  ext x
  rw [mem_ker,Submodule.mem_map]
  change (up M x.1,(longRows p).mulVecLin x.1,L x.1+x.2)=(0,0,0) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    have hh (j : Fin H) : (fun i => x.1 (i,j)) ∈ range p.U.mulVecLin := by
      rw [← he,mem_ker]
      funext i
      exact congrFun h₀ (i,j)
    choose v hv using hh
    let z := fun ij : Fin N × Fin H => v ij.2 ij.1
    have ht : up p.U z=x.1 := by
      funext ij
      exact congrFun (hv ij.2) ij.1
    refine ⟨z,?_,Prod.ext ht ?_⟩
    · rw [mem_ker,mulVecLin_apply,← along_short,ht]
      exact h₁
    · change -L (up p.U z)=x.2
      rw [ht]
      exact (neg_eq_of_add_eq_zero_right h₂)
  · rintro ⟨z,hz,rfl⟩
    change up M (up p.U z)=0 ∧ longRows p *ᵥ up p.U z=0 ∧ L (up p.U z) + -L (up p.U z)=0
    refine ⟨?_,(along_short p z).trans (mem_ker.mp hz),add_neg_cancel _⟩
    funext ij
    have hh : (fun i => up p.U z (i,ij.2)) ∈ ker M.mulVecLin := by
      rw [he]
      exact ⟨fun k => z (k,ij.2),rfl⟩
    exact congrFun (mem_ker.mp hh) ij.1

end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Normalize -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix LinearMap Module
noncomputable section

/-- An invertible change of the H column coordinates puts a full leading
F by H block in the form [I | 0]. The last k coordinates are free. -/
theorem normalize_leading {F H k : ℕ} (A : Matrix (Fin F) (Fin H) ℂ)
    (h : A.rank=F) (hd : F+k=H) :
    ∃ E : ((Fin F → ℂ) × (Fin k → ℂ)) ≃ₗ[ℂ] (Fin H → ℂ),
      ∀ z,A *ᵥ E z=z.1 := by
  have hs : Function.Surjective A.mulVecLin := by
    rw [← range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_range,h,finrank_pi,Fintype.card_fin]
  obtain ⟨B,hb⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective A.mulVec from hs)
  obtain ⟨R,hr,he⟩ := exact_right A h hd
  let T := B.mulVecLin.coprod R.mulVecLin
  have hT (z) : A *ᵥ T z=z.1 := by
    have hrz : R.mulVecLin z.2 ∈ ker A.mulVecLin := by rw [← he];exact ⟨_,rfl⟩
    have hz : A *ᵥ R.mulVecLin z.2=0 := mem_ker.mp hrz
    change A *ᵥ (B *ᵥ z.1 + R.mulVecLin z.2) = _
    rw [mulVec_add,mulVec_mulVec,hb,one_mulVec,hz,add_zero]
  have hi : Function.Injective T := by
    intro u v huv
    have heq : u.1=v.1 := by rw [← hT u,← hT v,huv]
    apply Prod.ext heq
    apply full_inj R (by simpa using hr)
    change B.mulVecLin u.1 + R.mulVecLin u.2=B.mulVecLin v.1+R.mulVecLin v.2 at huv
    rw [heq] at huv
    exact add_left_cancel huv
  have ho : Function.Surjective T := by
    intro x
    have hx : x - B *ᵥ (A *ᵥ x) ∈ range R.mulVecLin := by
      rw [he,mem_ker,mulVecLin_apply,mulVec_sub,mulVec_mulVec,hb,one_mulVec,sub_self]
    obtain ⟨z,hz⟩ := hx
    refine ⟨(A *ᵥ x,z),?_⟩
    change B *ᵥ (A *ᵥ x)+R.mulVecLin z=x
    rw [hz,add_sub_cancel]
  exact ⟨LinearEquiv.ofBijective T ⟨hi,ho⟩,hT⟩
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- StackRank -/

namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap
noncomputable section
variable {n N F H d k : ℕ}

theorem stacked_rank (p : Params n N F H) (M : Matrix (Fin d) (Fin n) ℂ)
    (L : (Fin n × Fin H → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ))
    (he : ker M.mulVecLin=range p.U.mulVecLin) (hd : N+d=n)
    (hi : p.U.rank=N) (hp : outer p) :
    finrank ℂ (range (stacked p M L)) = d*H+n*k+min (N*H) (n*F) := by
  have hg := finrank_range_add_finrank_ker (stacked p M L)
  rw [graph_kernel p M L he] at hg
  have heq : (ker (equations p)).map (graphUp p L) =
      range ((graphUp p L).comp (ker (equations p)).subtype) := by
    rw [range_comp,Submodule.range_subtype]
  have hker := nullity_outer p hp
  unfold equations at heq hker
  rw [heq,finrank_range_of_inj (show Function.Injective
    ((graphUp p L).comp (ker (pencil p.l p.U p.P).mulVecLin).subtype) from
      (graph_inj p L hi).comp (ker (pencil p.l p.U p.P).mulVecLin).subtype_injective),
    hker] at hg
  simp only [finrank_prod,finrank_pi,Fintype.card_prod,Fintype.card_fin] at hg
  have hbal : N*H+d*H=n*H := by rw [← add_mul,hd]
  omega

/-- The combined long equations and the two short blocks of §3. The last
k equations uniquely determine the last k coordinates in each column. -/
theorem combined_template (hN : 0<N) (hd : N+d=n) (hF : 0<F) (hf : F≤H)
    (hn' : 2*n≤5*N) (hf' : 2*(H+1)≤5*F) :
    ∃ (p : Params n N F (H+1)) (M : Matrix (Fin d) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=d ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (leading p).rank=F ∧
      outer p ∧ outer (restrictP p) ∧
      finrank ℂ (range (contract p)) = min (N*(H+1)-n*F) N ∧
      ∀ (k : ℕ) (L : (Fin n × Fin (H+1) → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ)),
        finrank ℂ (range (stacked p M L)) =
          min (n*(H+1+k)) (d*(H+1)+n*(F+k)) := by
  obtain ⟨p,hi,hu,hl,h,hr,hc⟩ := transverse hN (by omega) hF hf hn' hf'
  obtain ⟨M,hm,he⟩ := exact_left p.U hu hd
  refine ⟨p,M,hi,hu,hm,he,hl,h,hr,hc,?_⟩
  intro k L
  rw [stacked_rank p M L he hd hu h,mul_add n (H+1),mul_add n F]
  have hbal : N*(H+1)+d*(H+1)=n*(H+1) := by rw [← add_mul,hd]
  omega
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Unbalanced -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap
noncomputable section

/-- §4.3, both assignments of the long/short paths. The short equations
have total height 2w. This includes odd parity in the hypothesis.
The separate middle block of w equations is not part of stacked. -/
theorem long_and_short (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    h>k ∧ N>w ∧
    ∃ (p : Params n N f ((h-1)+1)) (M : Matrix (Fin (2*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (leading p).rank=f ∧
      (∃ E : ((Fin f → ℂ) × (Fin k → ℂ)) ≃ₗ[ℂ] (Fin ((h-1)+1) → ℂ),
        ∀ z, leading p *ᵥ E z=z.1) ∧
      outer p ∧ outer (restrictP p) ∧
      finrank ℂ (range (contract p)) = min (k*n-2*h*w) N ∧
      ∀ L : (Fin n × Fin ((h-1)+1) → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ),
        finrank ℂ (range (stacked p M L)) = min ((h+k)*n) (h*(n+2*w)) := by
  have h₀ : 3*h≥5*k := by omega
  let N := n-2*w
  let f := h-k
  have h₁ : N+2*w=n := by omega
  have h₂ : f+k=h := by omega
  obtain ⟨p,M,hi,hu,hm,hmu,hp,hb,hr,hc,hl⟩ :=
    combined_template (H:=h-1) (N:=N) (d:=2*w) (F:=f) (n:=n)
      (by omega) h₁ (by omega) (by omega) (by omega) (by omega)
  refine ⟨by omega,by omega,p,M,hi,hu,hm,hmu,hp,normalize_leading _ hp (by omega),hb,hr,?_,?_⟩
  · have ha : N*((h-1)+1)+2*h*w=n*f+k*n := by
      rw [show h-1+1=h from by omega]
      nlinarith [congrArg (fun z => z*h) h₁,congrArg (fun z => n*z) h₂]
    rw [hc,show N*((h-1)+1)-n*f=k*n-2*h*w from by omega]
  · intro L
    rw [hl k L,show h-1+1=h from by omega,h₂,mul_comm n (h+k)]
    congr 1
    ring
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- TwoBlocks -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open scoped Nat

/-- Arithmetic of the split in §6. The equalities for the two local
slacks are stated without truncated subtraction on the two sides. -/
theorem two_blocks (b c : ℕ) (hb : 5≤b) (hs : b+1<c) (hc : c<2*(b-1)) :
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    26*b<15*r → 4*r<7*b →
    let u := 2*b-r
    let K := 2*r-3*b
    let G := K-u
    let a₀ := u-G
    let T₁ := b+1
    let T₂ := c-b-1
    let p₁ := b+u
    let p₂ := K
    let σ := r*(b+c+1)-3*b*c
    T₁+T₂=c ∧ p₁+p₂=r ∧
    0<T₁ ∧ T₁<p₁ ∧ 0<T₂ ∧ T₂<p₂ ∧
    p₁≤r ∧ p₂≤r ∧ 0<u ∧ u<K ∧ 0<G ∧ G<u ∧
    u≤2*G ∧ 0<a₀ ∧ 3*a₀<G ∧ a₀≤r-p₁ ∧ a₀≤r-p₂ ∧
    r*T₁+p₁*(b+1)=3*b*T₁ ∧ r*T₂+p₂*(b+1)=3*b*T₂+σ := by
  intro r hl hu u K G a₀ T₁ T₂ p₁ p₂ σ
  have hr : 3*b*c ≤ (3+b+c-2)*r :=
    (ceilDiv_le_iff_le_mul (by omega : 0<3+b+c-2)).mp (le_refl r)
  rw [show 3+b+c-2=b+c+1 from by omega] at hr
  have hk : c-b≤K := by
    by_contra hh
    have hm := Nat.mul_le_mul_left (b+c+1) (show 2*r≤2*b+c-1 by omega)
    have hp : 0<(c-b-1)*(2*b-c-1) := Nat.mul_pos (by omega) (by omega)
    have ht := Nat.sub_add_cancel (show 1≤2*b+c by omega)
    have h₁ : c-b-1+b+1=c := by omega
    have h₂ : 2*b-c-1+c+1=2*b := by omega
    nlinarith only [hr,hm,hp,congrArg (fun z => z*(b+c+1)) ht,
      congrArg (fun z => z*(2*b-c-1)) h₁,congrArg (fun z => c*z) h₂,
      congrArg (fun z => z*b) h₂,h₂]
  have he₁ : r*T₁+p₁*(b+1)=3*b*T₁ := by
    change r*(b+1)+p₁*(b+1)=3*b*(b+1)
    rw [← add_mul,show r+p₁=3*b from by omega]
  have he₂ : r*T₂+p₂*(b+1)=3*b*T₂+σ := by
    have hσ : σ+3*b*c=r*(b+c+1) :=
      Nat.sub_add_cancel (by simpa only [mul_comm r] using hr)
    nlinarith only [hσ,he₁,congrArg (fun z => r*z) (show T₁+T₂=c from by omega),
      congrArg (fun z => 3*b*z) (show T₁+T₂=c from by omega),
      congrArg (fun z => z*(b+1)) (show p₁+p₂=r from by omega)]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,he₁,he₂⟩
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Middle -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap
noncomputable section
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X]

theorem best_linear (w : ℕ) :
    ∃ f : X →ₗ[ℂ] (Fin w → ℂ), finrank ℂ (range f) = min (finrank ℂ X) w := by
  rcases le_total (finrank ℂ X) w with h|h
  · have hn : finrank ℂ X ≤ finrank ℂ (Fin w → ℂ) := by simpa using h
    obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hn
    exact ⟨f,(finrank_range_of_inj hf).trans (min_eq_left h).symm⟩
  · have hn : finrank ℂ (Fin w → ℂ) ≤ finrank ℂ X := by simpa using h
    obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hn
    obtain ⟨f,hf⟩ := g.exists_leftInverse_of_injective (ker_eq_bot.mpr hg)
    have hs : Function.Surjective f := fun y => ⟨g y,DFunLike.congr_fun hf y⟩
    refine ⟨f,?_⟩
    rw [range_eq_top.mpr hs,min_eq_right h]
    simp

theorem best_post (T : X →ₗ[ℂ] Y) (w : ℕ) :
    ∃ f : Y →ₗ[ℂ] (Fin w → ℂ),
      finrank ℂ (range (f.comp T))=min (finrank ℂ (range T)) w := by
  let W := range T
  obtain ⟨P,hP⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨f,hf⟩ := best_linear (X:=W) w
  have hs : Function.Surjective (P.comp T) := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    refine ⟨x,?_⟩
    change P (T x) = _
    rw [hx]
    exact DFunLike.congr_fun hP y
  refine ⟨f.comp P,?_⟩
  rw [comp_assoc,range_comp_of_range_eq_top f (range_eq_top.mpr hs)]
  exact hf

theorem middle_rank {n N F H w : ℕ} (p : Params n N F (H+1))
    (hu : p.U.rank=N) (h : outer p) (hr : outer (restrictP p)) (hw : w≤N) :
    ∃ D : Matrix (Fin w) (Fin n) ℂ,
      finrank ℂ (range (D.mulVecLin.comp (p.U.mulVecLin.comp (contract p)))) =
        min (N*(H+1)-n*F) w := by
  have hi := full_inj p.U (by simpa using hu)
  have hm : finrank ℂ (range (p.U.mulVecLin.comp (contract p))) =
      min (N*(H+1)-n*F) N := by
    rw [range_comp,map_dim _ hi,contraction_dim p h hr]
  obtain ⟨f,hf⟩ := best_post (p.U.mulVecLin.comp (contract p)) w
  have he : (toMatrix' f).mulVecLin=f := toLin'_toMatrix' f
  refine ⟨toMatrix' f,?_⟩
  rw [he,hf,hm,min_assoc,min_eq_right hw]
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Augment -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ X]

theorem rank_pair (A : X →ₗ[ℂ] Y) (B : X →ₗ[ℂ] Z) :
    finrank ℂ (range (A.prod B)) = finrank ℂ (range A) +
      finrank ℂ (range (B.comp (ker A).subtype)) := by
  let T := B.comp (ker A).subtype
  have hs : ker (A.prod B) = range ((ker A).subtype.comp (ker T).subtype) := by
    ext x
    rw [mem_ker]
    change (A x,B x)=(0,0) ↔ _
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨⟨x,mem_ker.mpr h⟩,mem_ker.mpr g⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨mem_ker.mp x.val.property,mem_ker.mp x.property⟩
  have he := finrank_range_add_finrank_ker (A.prod B)
  rw [hs,finrank_range_of_inj (show Function.Injective ((ker A).subtype.comp
    (ker T).subtype) from (ker A).subtype_injective.comp (ker T).subtype_injective)] at he
  have hA := finrank_range_add_finrank_ker A
  have hT := finrank_range_add_finrank_ker T
  change _ = _ + finrank ℂ (range T)
  omega

variable {n N F H d k w : ℕ}

def middleRow (k H : ℕ) (D : Matrix (Fin w) (Fin n) ℂ) :
    ((Fin n × Fin (H+1) → ℂ) × (Fin n × Fin k → ℂ)) →ₗ[ℂ] (Fin w → ℂ) where
  toFun z := D *ᵥ fun i => z.1 (i,Fin.last H)
  map_add' x y := mulVec_add D (fun i => x.1 (i,Fin.last H)) (fun i => y.1 (i,Fin.last H))
  map_smul' t x := mulVec_smul D t (fun i => x.1 (i,Fin.last H))

theorem middle_image (p : Params n N F (H+1)) (M : Matrix (Fin d) (Fin n) ℂ)
    (L : (Fin n × Fin (H+1) → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ))
    (he : ker M.mulVecLin=range p.U.mulVecLin) (D : Matrix (Fin w) (Fin n) ℂ) :
    range ((middleRow k H D).comp (ker (stacked p M L)).subtype) =
    range (D.mulVecLin.comp (p.U.mulVecLin.comp (contract p))) := by
  rw [range_comp,Submodule.range_subtype,graph_kernel p M L he]
  rw [← Submodule.range_subtype (ker (pencil p.l p.U p.P).mulVecLin),← range_comp,← range_comp]
  rfl

theorem augmented (p : Params n N F (H+1)) (M : Matrix (Fin d) (Fin n) ℂ)
    (he : ker M.mulVecLin=range p.U.mulVecLin) (hd : N+d=n)
    (hi : p.U.rank=N) (hp : outer p) (hr : outer (restrictP p)) (hw : w≤N) :
    ∃ D : Matrix (Fin w) (Fin n) ℂ, ∀ k : ℕ,
      ∀ L : (Fin n × Fin (H+1) → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ),
      finrank ℂ (range ((stacked p M L).prod (middleRow k H D))) =
        min (n*(H+1+k)) (d*(H+1)+n*(F+k)+w) := by
  obtain ⟨D,hD⟩ := middle_rank p hi hp hr hw
  refine ⟨D,?_⟩
  intro k L
  rw [rank_pair,middle_image p M L he,hD,stacked_rank p M L he hd hi hp,
     mul_add n (H+1),mul_add n F]
  have hbal : N*(H+1)+d*(H+1)=n*(H+1) := by rw [← add_mul,hd]
  omega
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Template -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap

/-- Direct-sum rank including the abstract middle equations. A single tuple
works for all bottom maps L. One still has to realize these terms from the
actual pole matrices in the tensor proof. -/
theorem template (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
      (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (leading p).rank=f ∧
      (∃ E : ((Fin f → ℂ) × (Fin k → ℂ)) ≃ₗ[ℂ] (Fin ((h-1)+1) → ℂ),
        ∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ L : (Fin n × Fin ((h-1)+1) → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ),
        finrank ℂ (range (stacked p M L)) = min ((h+k)*n) (h*(n+2*w)) ∧
        finrank ℂ (range ((stacked p M L).prod (middleRow k (h-1) D))) =
          min ((h+k)*n) (h*(n+2*w)+e*w) := by
  obtain ⟨h₁,h₂,p,M,hi,hu,hm,hkM,hl,hE,hp,hr,_,hs⟩ :=
    long_and_short h k n w e he hk hw hk' hn'
  have hw' : e*w ≤ n-2*w := by
    exact (Nat.mul_le_mul_right w he).trans (by rw [one_mul];omega)
  obtain ⟨D,hD⟩ := augmented p M hkM (by omega) hu hp hr hw'
  refine ⟨p,M,D,hi,hu,hm,hkM,hl,hE,?_⟩
  intro L
  refine ⟨hs L,?_⟩
  rw [hD k L,show h-1+1=h by omega,show h-k+k=h by omega,mul_comm n (h+k)]
  congr 1
  ring
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Perturb -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap Polynomial
noncomputable section
variable {V W Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ V]

/-- Rank cannot fall along an affine pencil outside a finite set.
The projection is fixed at zero even when the starting rank is not maximal. -/
theorem pencil_good (A B : V →ₗ[ℂ] W) :
    {t : ℂ | finrank ℂ (range (A+t • B)) < finrank ℂ (range A)}.Finite := by
  classical
  let r := finrank ℂ (range A)
  obtain ⟨P,hP⟩ := best_post A r
  rw [min_self] at hP
  let b := finBasis ℂ V
  let c := Pi.basisFun ℂ (Fin r)
  let T := LinearMap.toMatrix b c
  have hT (f : V →ₗ[ℂ] (Fin r → ℂ)) : (T f).rank=finrank ℂ (range f) := by
    rw [rank_eq_finrank_range_toLin _ c b]
    unfold T
    rw [toLin_toMatrix]
  let S : Matrix (Fin r) (Fin (finrank ℂ V)) ℂ[X] := fun i j =>
    Polynomial.C (T (P.comp A) i j) + Polynomial.X * Polynomial.C (T (P.comp B) i j)
  have hS (t : ℂ) : (atPoint S t).rank = finrank ℂ (range (P.comp (A+t • B))) := by
    rw [← hT]
    have he : atPoint S t = T (P.comp (A+t • B)) := by
      rw [comp_add,comp_smul,map_add,map_smul]
      ext i j
      rw [atPoint,Matrix.map_apply]
      change (Polynomial.C (T (P.comp A) i j) + Polynomial.X * Polynomial.C (T (P.comp B) i j) : ℂ[X]).eval t = _
      rw [eval_add,eval_C,eval_mul,eval_X,eval_C,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    rw [he]
  obtain ⟨p,hp,hs⟩ := right_minor S (by rw [hS,zero_smul,add_zero,hP,Fintype.card_fin])
  refine p.roots.toFinset.finite_toSet.subset ?_
  intro t ht
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hp).mpr
  by_contra h
  have hr := hs t h
  rw [hS,Fintype.card_fin,range_comp] at hr
  exact (not_lt_of_ge (hr.ge.trans (Submodule.finrank_map_le _ _))) ht

/-- An actual first-order perturbation of the middle rows, with
unrestricted simultaneous first-order changes in the primary rows. -/
theorem finite_middle (A B : V →ₗ[ℂ] W) (C D : V →ₗ[ℂ] Z) (bad : Set ℂ)
    (hbad : bad.Finite) :
    ∃ t : ℂ, t≠0 ∧ t∉bad ∧
      finrank ℂ (range (A.prod C)) ≤ finrank ℂ (range ((A+t • B).prod (t • (C+t • D)))) := by
  obtain ⟨t,ht⟩ := ((pencil_good (A.prod C) (B.prod D)).union
    (hbad.insert 0)).exists_notMem
  simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,not_or,not_lt] at ht
  have he : A.prod C + t • B.prod D = (A+t • B).prod (C+t • D) := rfl
  rw [he] at ht
  refine ⟨t,ht.2.1,ht.2.2,?_⟩
  have h₁ := finrank_range_add_finrank_ker ((A+t • B).prod (C+t • D))
  have h₂ := finrank_range_add_finrank_ker ((A+t • B).prod (t • (C+t • D)))
  rw [ker_prod,ker_smul _ _ ht.2.1,← ker_prod] at h₂
  exact ht.1.trans (Nat.le_of_add_le_add_right (h₁.trans h₂.symm).le)
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- DropRank -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Module LinearMap
variable {V W Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ V]

/-- For a two-pole base A and extra term B, keep all base rank and
the rank of the projected first variation on its kernel. -/
theorem projected_rank (A B : V →ₗ[ℂ] W) (P : W →ₗ[ℂ] Z)
    (hP : P.comp A=0) (bad : Set ℂ) (hb : bad.Finite) :
    ∃ t : ℂ, t≠0 ∧ t∉bad ∧
      finrank ℂ (range A) + finrank ℂ (range ((P.comp B).comp (ker A).subtype)) ≤
        finrank ℂ (range (A+t • B)) := by
  obtain ⟨t,ht,ht',h⟩ := finite_middle A B (P.comp B) 0 bad hb
  rw [smul_zero,add_zero,rank_pair] at h
  have hk : ker (A+t • B) ≤ ker (t • (P.comp B)) := by
    intro x hx
    have h₀ := congrArg P (mem_ker.mp hx)
    rw [map_zero,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,← comp_apply,hP,
      LinearMap.zero_apply,zero_add] at h₀
    exact mem_ker.mpr h₀
  have h₁ := finrank_range_add_finrank_ker ((A+t • B).prod (t • (P.comp B)))
  have h₂ := finrank_range_add_finrank_ker (A+t • B)
  rw [ker_prod,inf_eq_left.mpr hk] at h₁
  exact ⟨t,ht,ht',h.trans (Nat.le_of_add_le_add_right (h₁.trans h₂.symm).le)⟩
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- Specialize -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Matrix Module LinearMap
/-- Finite specialization of §3 for the normal equations. Higher order terms
are allowed in the middle, and the original rows need not be fixed. -/
theorem specialize_template (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
      (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (leading p).rank=f ∧
      (∃ E : ((Fin f → ℂ) × (Fin k → ℂ)) ≃ₗ[ℂ] (Fin ((h-1)+1) → ℂ),
        ∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (L : (Fin n × Fin ((h-1)+1) → ℂ) →ₗ[ℂ] (Fin n × Fin k → ℂ))
        (B : ((Fin n × Fin ((h-1)+1) → ℂ) × (Fin n × Fin k → ℂ)) →ₗ[ℂ]
          ((Fin (2*w) × Fin ((h-1)+1) → ℂ) × (Fin n × Fin f → ℂ) × (Fin n × Fin k → ℂ)))
        (D' : ((Fin n × Fin ((h-1)+1) → ℂ) × (Fin n × Fin k → ℂ)) →ₗ[ℂ]
          (Fin (e*w) → ℂ)) (bad : Set ℂ), bad.Finite →
        ∃ t : ℂ, t≠0 ∧ t∉bad ∧
        finrank ℂ (range ((stacked p M L+t • B).prod (t • (middleRow k (h-1) D+t • D')))) =
          min ((h+k)*n) (h*(n+2*w)+e*w) := by
  obtain ⟨p,M,D,hi,hu,hm,hkM,hl,hE,hs⟩ := template h k n w e he hk hw hk' hn'
  refine ⟨p,M,D,hi,hu,hm,hkM,hl,hE,?_⟩
  intro L B D' bad hb
  obtain ⟨t,ht,ht',hr⟩ := finite_middle (stacked p M L) B (middleRow k (h-1) D) D' bad hb
  rw [(hs L).2] at hr
  refine ⟨t,ht,ht',le_antisymm ?_ hr⟩
  let A := (stacked p M L+t • B).prod (t • (middleRow k (h-1) D+t • D'))
  have H₁ := finrank_range_le A
  have H₂ := (range A).finrank_le
  simp only [finrank_prod,finrank_pi,Fintype.card_prod,Fintype.card_fin,
    show h-1+1=h by omega] at H₁ H₂
  apply le_min
  · exact H₁.trans (by apply le_of_eq;ring)
  · have hf : h-k+k=h := by omega
    exact H₂.trans (by nlinarith only [congrArg (fun a => n*a) hf])
end ResearchVerification.Friedland.RectH2.FourierMatching
end


section
/- DiagCore -/
namespace ResearchVerification.Friedland.RectH2.FourierMatching
open Finset
noncomputable section
/-- Coefficients are extended by zero outside the indicated support. -/
def pulse (j : ℕ) (v : ℂ) (i : ℕ) := if i=j then v else 0
def anti (d : ℕ) (C V : ℕ → ℂ) := ∑ i ∈ range (d+1), C i * V (d-i)
theorem anti_add (d : ℕ) (f g u : ℕ → ℂ) :
    anti d (f+g) u = anti d f u + anti d g u := by
  simp only [anti,Pi.add_apply,add_mul,sum_add_distrib]
theorem anti_pulse (d i : ℕ) (x : ℂ) (u : ℕ → ℂ) :
    anti d (pulse i x) u=if i≤d then x*u (d-i) else 0 := by
  simp [anti,pulse,ite_mul,Finset.sum_ite_eq']

def highC (p₀ p₁ p₂ : ℂ) := pulse 3 p₀ + pulse 4 p₁ + pulse 1 p₂
def highV (t : ℕ) (z : ℂ) := pulse (t-2) 1 + pulse (t-3) z + pulse t (z^2)
def tailV (t : ℕ) (a b c ε : ℂ) := pulse (t-1) a + pulse t b + pulse 0 (ε*c)
def lowV (p₀ p₁ p₂ : ℂ) := pulse 2 p₀ + pulse 1 p₁ + pulse 0 p₂
def lowC (t : ℕ) (z : ℂ) := pulse (t-3) 1 + pulse (t-2) z + pulse (t-1) (z^2)

/-- HIGH: at t = 3 the perturbation also changes the second short row.
Dropping either error term would give the wrong formula. -/
theorem high_coefficients (t : ℕ) (ht : 3≤t) (p₀ p₁ p₂ z a b c ε m : ℂ) :
    anti (t+1) (highC p₀ p₁ p₂) (highV t z) = p₀ + p₁*z + p₂*z^2 ∧
    anti t (highC p₀ p₁ p₂) (tailV t a b c ε) =
      p₂*a + ε*(if t=3 then p₀*c else if t=4 then p₁*c else 0) ∧
    anti (t+1) (highC p₀ p₁ p₂) (tailV t a b c ε) =
      p₂*b + ε*(if t=3 then p₁*c else 0) ∧
    anti t (pulse t m) (tailV t a b c ε) = ε*(m*c) := by
  rcases (show t=3 ∨ t=4 ∨ 5≤t from by omega) with rfl|rfl|h
  all_goals
    simp (disch := omega) only [highC,anti_add,anti_pulse,highV,tailV,Pi.add_apply,
      pulse,if_pos,if_neg,ite_true]
    exact ⟨by ring,by ring,by ring,by ring⟩

/-- LOW: the extra p₁*a term is the triangular row correction. -/
theorem low_coefficients (t : ℕ) (ht : 3≤t) (p₀ p₁ p₂ z a b c ε m : ℂ) :
    anti (t-1) (lowV p₀ p₁ p₂) (lowC t z) = p₀ + p₁*z + p₂*z^2 ∧
    anti (t-1) (lowV p₀ p₁ p₂) (tailV t a b c ε) = p₂*a+ε*(if t=3 then p₀*c else 0) ∧
    anti t (lowV p₀ p₁ p₂) (tailV t a b c ε) = p₂*b+p₁*a ∧
    anti t (pulse t m) (tailV t a b c ε) = ε*(m*c) := by
  rcases (show t=3 ∨ 4≤t from by omega) with rfl|h
  all_goals
    simp (disch := omega) only [lowV,anti_add,anti_pulse,lowC,tailV,Pi.add_apply,
      pulse,if_pos,if_neg,ite_true]
    exact ⟨by ring,by ring,by ring,by ring⟩
end
end ResearchVerification.Friedland.RectH2.FourierMatching
end

#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.structured_three
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.repair_rank
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.joint_rank
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.transverse
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.normalize_leading
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.combined_template
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.long_and_short
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.two_blocks
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.middle_rank
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.augmented
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.template
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.pencil_good
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.finite_middle
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.projected_rank
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.specialize_template
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.high_coefficients
#print axioms ResearchVerification.Friedland.RectH2.FourierMatching.low_coefficients

section
/- AntiPrimary.lean -/
/-! §4 of the unbalanced-chain proof. In the LOW case the axes are
interchanged before taking anti-diagonal sums. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1600000

abbrev Row (m : ℕ) := Fin m → ℂ
abbrev Table (n m : ℕ) := Fin n × Fin m → ℂ
abbrev Source (n H k : ℕ) := Table n H × Table n k
abbrev BasisMap (F k H : ℕ) := (Row F × Row k) ≃ₗ[ℂ] Row H
variable {n N F H k : ℕ}
def atRow (x : Table n H) (i : Fin n) : Row H := fun j => x (i,j)
def top (p : Params n N F H) (r : Fin 3) (x : Row H) : Row F :=
  fun j => ∑ a, p.P (r,j) a*x a

def coeff₀ (p : Params n N F H) (E : BasisMap F k H) (x : Source n H k) (i : Fin n) :=
  E (top p 0 (atRow x.1 i),atRow x.2 i)
def coeff₁ (p : Params n N F H) (E : BasisMap F k H) (v : Row H) :=
  E (top p 1 v,0)
def bottom (p : Params n N F H) (E : BasisMap F k H) :
    Table n H →ₗ[ℂ] Table n k where
  toFun v ij := (p.l ij.1)^2 * (E.symm (atRow v ij.1)).2 ij.2
  map_add' x y := by
    funext ij
    rw [show atRow (x+y) ij.1 = atRow x ij.1 + atRow y ij.1 from rfl,map_add]
    simp [mul_add]
  map_smul' t x := by
    funext ij
    rw [show atRow (t • x) ij.1 = t • atRow x ij.1 from rfl,map_smul]
    simp [mul_left_comm]

def longEntry (low : Bool) (t : ℕ) (a b c z : ℂ) : ℂ :=
  if low then anti (t-1) (lowV a b c) (lowC t z)
  else anti (t+1) (highC a b c) (highV t z)

def longPath (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (x : Source n H k) (i : Fin n) : Row H :=
  fun j => longEntry low t (coeff₀ p E x i j)
    (coeff₁ p E (atRow x.1 i) j) (x.1 (i,j)) (p.l i)

theorem long_entry (low : Bool) (t : ℕ) (ht : 3≤t) (a b c z : ℂ) :
    longEntry low t a b c z=a+b*z+c*z^2 := by
  cases low
  · exact (high_coefficients t ht a b c z 0 0 0 0 0).1
  · exact (low_coefficients t ht a b c z 0 0 0 0 0).1

theorem long_form (p : Params n N F H) (x : Table n H) (i : Fin n) (j : Fin F) :
    (longRows p).mulVecLin x (i,j) =
      top p 0 (atRow x i) j + top p 1 (atRow x i) j*p.l i +
        (leading p *ᵥ atRow x i) j*(p.l i)^2 := by
  simp only [Matrix.mulVecLin_apply,longRows,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    ite_mul,zero_mul]
  simp_rw [← Finset.ite_sum_zero]
  rw [Finset.sum_ite_eq,if_pos (mem_univ _)]
  simp only [top,leading,atRow,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp [Fin.sum_univ_succ]
  ring

/-- The last k equations are solved using the same leading-coefficient
normalization as the first F equations, even for the hyperplane restriction. -/
theorem long_path (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (hE : ∀ z, leading p *ᵥ E z=z.1)
    (x : Source n H k) (i : Fin n) :
    E.symm (longPath low t p E x i) =
      (atRow ((longRows p).mulVecLin x.1) i, atRow (bottom p E x.1+x.2) i) := by
  have hl : longPath low t p E x i = coeff₀ p E x i +
      p.l i • coeff₁ p E (atRow x.1 i) + (p.l i)^2 • atRow x.1 i := by
    funext j
    simp only [longPath,long_entry low t ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold atRow
    ring
  have hz := hE (E.symm (atRow x.1 i))
  rw [E.apply_symm_apply] at hz
  rw [hl,map_add,map_add,map_smul,map_smul,coeff₀,coeff₁,
    E.symm_apply_apply,E.symm_apply_apply]
  apply Prod.ext
  · funext j
    change _ = (longRows p).mulVecLin x.1 (i,j)
    rw [long_form,hz]
    simp [mul_comm]
  · funext j
    simp [bottom,atRow,add_comm]
#print axioms long_path
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiShort.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n N F H k w d : ℕ}

def shortEntry (low second : Bool) (t : ℕ) (a b c ε x y z : ℂ) :=
  if low then anti (if second then t else t-1) (lowV x y z) (tailV t a b c ε)
  else anti (if second then t+1 else t) (highC x y z) (tailV t a b c ε)

/-- Includes both endpoint errors t=3 and t=4. -/
theorem short_formula (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    shortEntry low second t a b c ε x y z =
      if low then
        if second then z*b+y*a else z*a+ε*(if t=3 then x*c else 0)
      else
        if second then z*b+ε*(if t=3 then y*c else 0)
        else z*a+ε*(if t=3 then x*c else if t=4 then y*c else 0) := by
  have hh := high_coefficients t ht x y z 0 a b c ε 0
  have hl := low_coefficients t ht x y z 0 a b c ε 0
  cases low <;> cases second
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hl.2.1
  · exact hl.2.2.1

theorem short_affine (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    shortEntry low second t a b c ε x y z =
      shortEntry low second t a b c 0 x y z +
      ε*(shortEntry low second t a b c 1 x y z - shortEntry low second t a b c 0 x y z) := by
  simp only [short_formula low second t ht]
  split_ifs <;> ring

theorem short_linear (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    shortEntry low second t a b c ε x y z =
      shortEntry low second t a b c ε 1 0 0 * x +
      shortEntry low second t a b c ε 0 1 0 * y +
      shortEntry low second t a b c ε 0 0 1 * z := by
  simp only [short_formula low second t ht]
  split_ifs <;> ring

theorem top_add (p : Params n N F H) (s : Fin 3) (x y : Row H) :
    top p s (x+y)=top p s x+top p s y := by
  funext j
  simp [top,mul_add,sum_add_distrib]

theorem top_smul (p : Params n N F H) (s : Fin 3) (a : ℂ) (x : Row H) :
    top p s (a • x)=a • top p s x := by
  funext j
  simp [top,mul_sum,mul_left_comm]

def op₁ (p : Params n N F H) (E : BasisMap F k H) : Row H →ₗ[ℂ] Row H where
  toFun := coeff₁ p E
  map_add' x y := by
    unfold coeff₁
    rw [top_add,← map_add]
    simp
  map_smul' a x := by
    unfold coeff₁
    rw [top_smul,RingHom.id_apply,← map_smul]
    simp

def col₀ (p : Params n N F H) (E : BasisMap F k H) (i : Fin n) :
    Source n H k →ₗ[ℂ] Row H where
  toFun x := coeff₀ p E x i
  map_add' x y := by
    unfold coeff₀
    rw [show atRow (x+y).1 i=atRow x.1 i + atRow y.1 i from rfl,top_add,← map_add]
    rfl
  map_smul' a x := by
    unfold coeff₀
    rw [show atRow (a • x).1 i=a • atRow x.1 i from rfl,top_smul,RingHom.id_apply,← map_smul]
    rfl

def col₂ (i : Fin n) : Source n H k →ₗ[ℂ] Row H where
  toFun x := atRow x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def firstId (r : Fin (2*w)) : Fin (2*w) :=
  ⟨if r.val<w then r.val else r.val-w,by split <;> omega⟩
def secondId (r : Fin (2*w)) : Fin (2*w) :=
  ⟨(firstId r).val+w,by simp only [firstId]; split <;> omega⟩
def isSecond (r : Fin (2*w)) := decide (w≤r.val)
def fill (D : Matrix (Fin d) (Fin n) ℂ) (r : Fin (2*w)) (i : Fin n) :=
  if h : (firstId r).val<d then D ⟨(firstId r).val,h⟩ i else 0

def shortTerm (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (r : Fin (2*w)) (i : Fin n) : Source n H k →ₗ[ℂ] Row H :=
  let f := shortEntry low (isSecond r) t (M (firstId r) i) (M (secondId r) i) (fill D r i) ε
  f 1 0 0 • col₀ p E i + f 0 1 0 • (op₁ p E).comp (col₂ i) + f 0 0 1 • col₂ i

def shortPath (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) : Source n H k →ₗ[ℂ] Table (2*w) H :=
  LinearMap.pi fun rj => (LinearMap.proj rj.2).comp (∑ i, shortTerm low t p E M D ε rj.1 i)

variable (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
include ht
theorem short_path (ε : ℂ) (x : Source n H k) (r : Fin (2*w)) (j : Fin H) :
    shortPath low t p E M D ε x (r,j) =
      ∑ i, shortEntry low (isSecond r) t (M (firstId r) i) (M (secondId r) i)
        (fill D r i) ε (coeff₀ p E x i j) (coeff₁ p E (atRow x.1 i) j) (x.1 (i,j)) := by
  change ((∑ i, shortTerm low t p E M D ε r i) x) j = _
  rw [LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (short_linear low (isSecond r) t ht _ _ _ _ _ _ _).symm

theorem short_line (ε : ℂ) :
    shortPath low t p E M D ε = shortPath low t p E M D 0 +
      ε • (shortPath low t p E M D 1 - shortPath low t p E M D 0) := by
  apply LinearMap.ext
  intro x
  funext ⟨r,j⟩
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,Pi.add_apply,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul,short_path low t ht,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => short_affine low _ t ht _ _ _ _ _ _ _
#print axioms short_path
#print axioms short_line
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiCorrect.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {n N F H k w d : ℕ}
theorem first_small (r : Fin (2*w)) : (firstId r).val < w := by
  simp only [firstId]
  split <;> omega

/-- Only the second LOW row contains a multiple of the first. -/
def shear (w : ℕ) (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Table (2*w) H →ₗ[ℂ] Table (2*w) H where
  toFun v rj := if low=true ∧ w≤rj.1.val then
    op₁ p E (atRow v (firstId rj.1)) rj.2 else 0
  map_add' x y := by
    funext rj
    rw [show atRow (x+y) (firstId rj.1) = atRow x (firstId rj.1)+atRow y (firstId rj.1) from rfl]
    simp only [map_add,Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext rj
    rw [show atRow (a • x) (firstId rj.1) = a • atRow x (firstId rj.1) from rfl]
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem shear_two (low : Bool) (p : Params n N F H) (E : BasisMap F k H)
    (x : Table (2*w) H) : shear w low p E (shear w low p E x)=0 := by
  funext ⟨r,j⟩
  have he : atRow (shear w low p E x) (firstId r)=0 := by
    funext i
    simp [atRow,shear,not_le.mpr (first_small r)]
  change (if low=true ∧ w≤r.val then
    op₁ p E (atRow (shear w low p E x) (firstId r)) j else 0)=0
  simp [he]

def correct (w : ℕ) (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :=
  LinearMap.id - shear w low p E

theorem correction (low : Bool) (p : Params n N F H) (E : BasisMap F k H)
    (x : Table (2*w) H) : correct w low p E (x+shear w low p E x)=x := by
  simp [correct,shear_two]

theorem no_loss (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Function.Injective (correct w low p E) := by
  have aux (x : Table (2*w) H) : correct w low p E x +
      shear w low p E (correct w low p E x) = x := by simp [correct,shear_two]
  intro x y h
  exact (aux x).symm.trans ((congrArg (fun z => z+shear w low p E z) h).trans (aux y))

theorem shear_entry (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (x : Table n H) (r : Fin (2*w)) (j : Fin H) :
    op₁ p E (atRow (up M x) r) j = ∑ i, coeff₁ p E (atRow x i) j*M r i := by
  have hu : atRow (up M x) r = ∑ i, M r i • atRow x i := by
    funext a
    simp [atRow,up,mulVec,dotProduct,Finset.sum_apply]
  rw [hu,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem short_zero (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (x : Source n H k) :
    shortPath low t p E M D 0 x = up M x.1 + shear w low p E (up M x.1) := by
  funext ⟨r,j⟩
  rw [short_path low t ht,Pi.add_apply]
  change _ = (∑ i,M r i * x.1 (i,j)) + (if low=true ∧ w≤r.val then
    op₁ p E (atRow (up M x.1) (firstId r)) j else 0)
  rw [shear_entry]
  by_cases h : w≤r.val
  · have hs : secondId r=r := by
      apply Fin.ext
      simp [secondId,firstId,not_lt.mpr h,Nat.sub_add_cancel h]
    cases low <;>
      simp [short_formula _ _ t ht,isSecond,h,hs,sum_add_distrib,mul_comm]
  · have hf : firstId r=r := by
      apply Fin.ext
      simp [firstId,lt_of_not_ge h]
    cases low <;> simp [short_formula _ _ t ht,isSecond,h,hf,mul_comm]

theorem short_normal (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) (x : Source n H k) :
    correct w low p E (shortPath low t p E M D ε x) = up M x.1 +
      ε • correct w low p E ((shortPath low t p E M D 1 - shortPath low t p E M D 0) x) := by
  rw [short_line low t ht p E M D ε,LinearMap.add_apply,LinearMap.smul_apply,map_add,
      map_smul,short_zero low t ht p E M D x,correction]
#print axioms short_normal
#print axioms no_loss
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiSpecialize.lean -/
/-! The secondary equation arrays of §4. Long rows are returned in
their original coordinates via E. No independent variation of individual
anti-diagonals is assumed. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 2500000
variable {n N F H k w d : ℕ}

def repack (n : ℕ) (E : BasisMap F k H) : (Table n F × Table n k) →ₗ[ℂ] Table n H where
  toFun v ij := E (atRow v.1 ij.1,atRow v.2 ij.1) ij.2
  map_add' x y := by
    funext ij
    exact congrFun (E.map_add (atRow x.1 ij.1,atRow x.2 ij.1)
      (atRow y.1 ij.1,atRow y.2 ij.1)) ij.2
  map_smul' a x := by
    funext ij
    exact congrFun (E.map_smul a (atRow x.1 ij.1,atRow x.2 ij.1)) ij.2

theorem pack_inj (E : BasisMap F k H) : Function.Injective (repack n E) := by
  intro x y h
  have he (i : Fin n) : (atRow x.1 i,atRow x.2 i)=(atRow y.1 i,atRow y.2 i) :=
    E.injective (funext fun j => congrFun h (i,j))
  apply Prod.ext
  · funext ⟨i,j⟩
    exact congrFun (congrArg Prod.fst (he i)) j
  · funext ⟨i,j⟩
    exact congrFun (congrArg Prod.snd (he i)) j

abbrev Primary (n H k w F : ℕ) := Table (2*w) H × Table n F × Table n k

def unstack (low : Bool) (p : Params n N F H) (E : BasisMap F k H) (w : ℕ) :
    Primary n H k w F →ₗ[ℂ] (Table (2*w) H × Table n H) :=
  LinearMap.prodMap (LinearMap.id + shear w low p E) (repack n E)

theorem unstack_inj (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Function.Injective (unstack low p E w) := by
  intro x y h
  apply Prod.ext
  · have hu : x.1+shear w low p E x.1=y.1+shear w low p E y.1 := congrArg Prod.fst h
    simpa only [correction] using congrArg (correct w low p E) hu
  · exact pack_inj E (congrArg Prod.snd h)

def variation (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) :
    Source n H k →ₗ[ℂ] Primary n H k w F :=
  ((correct w low p E).comp (shortPath low t p E M D 1-shortPath low t p E M D 0)).prod 0

def arrayMap (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) :=
  let U := stacked p M (bottom p E)
  let V := variation low t p E M D
  ((unstack low p E w).comp (U + ε • V)).prod (ε • middleRow k H D)

variable (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F (H+1))
    (E : BasisMap F k (H+1)) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ)
include ht

theorem actual_short (ε : ℂ) (x : Source n (H+1) k) :
    (arrayMap low t p E M D ε x).1.1 = shortPath low t p E M D ε x := by
  apply no_loss low p E
  let y := (stacked p M (bottom p E) + ε • variation low t p E M D) x
  change correct w low p E (y.1+shear w low p E y.1) = _
  rw [correction,short_normal low t ht]
  rfl

theorem actual_long (he : ∀ z, leading p *ᵥ E z=z.1)
    (ε : ℂ) (x : Source n (H+1) k) (i : Fin n) :
    atRow (arrayMap low t p E M D ε x).1.2 i = longPath low t p E x i := by
  have heq : ((stacked p M (bottom p E) + ε • variation low t p E M D) x).2 =
      (stacked p M (bottom p E) x).2 := by
    simp [variation]
  change atRow (repack n E (((stacked p M (bottom p E) + ε • variation low t p E M D) x).2)) i = _
  rw [heq]
  apply E.symm.injective
  rw [long_path low t ht p E he]
  exact E.symm_apply_apply (atRow ((longRows p).mulVecLin x.1) i, atRow (bottom p E x.1+x.2) i)

theorem actual_middle (ε : ℂ) (x : Source n (H+1) k) (r : Fin d) (a b : Fin n → ℂ) :
    (arrayMap low t p E M D ε x).2 r =
      ∑ i, anti t (pulse t (x.1 (i,Fin.last H))) (tailV t (a i) (b i) (D r i) ε) := by
  change ε * (∑ i, D r i * x.1 (i,Fin.last H)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(high_coefficients t ht 0 0 0 0 (a i) (b i) (D r i) ε (x.1 (i,Fin.last H))).2.2.2,
      mul_comm (D r i)]

omit ht in
theorem array_rank (ε : ℂ) :
    finrank ℂ (range (arrayMap low t p E M D ε)) =
    finrank ℂ (range ((stacked p M (bottom p E) + ε • variation low t p E M D).prod
      (ε • middleRow k H D))) := by
  let U := stacked p M (bottom p E) + ε • variation low t p E M D
  let V := ε • middleRow k H D
  have hk : ker (arrayMap low t p E M D ε) = ker (U.prod V) := by
    change ker (((unstack low p E w).comp U).prod V) = _
    rw [ker_prod,ker_prod,ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (unstack_inj low p E))]
  have h := finrank_range_add_finrank_ker (arrayMap low t p E M D ε)
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans (finrank_range_add_finrank_ker (U.prod V)).symm)
#print axioms actual_short
#print axioms actual_long
#print axioms actual_middle
#print axioms array_rank
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiRank.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000

/-- §4 in the two unbalanced cases. In HIGH take x=2h+e, k=y, n=z.
In LOW take the short-path count on the right to be 2h+e and set
k=z, n=y, w=x after swapping the indices. The parameters are common
to both choices of orientation and every length t≥3.
The rank here is that of the secondary anti-diagonal map. -/
theorem both_orientations (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (E : BasisMap f k ((h-1)+1))
      (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (low : Bool) (t : ℕ), 3≤t → ∀ bad : Set ℂ, bad.Finite →
        ∃ ε : ℂ, ε≠0 ∧ ε∉bad ∧
          finrank ℂ (range (arrayMap low t p E M D ε)) =
            min ((h+k)*n) (h*n+2*h*w+e*w) := by
  obtain ⟨p,M,D,hi,hu,hm,hkM,_,⟨E,heq⟩,hall⟩ :=
    specialize_template h k n w e he hk hw hk' hn'
  refine ⟨p,E,M,D,hi,hu,hm,hkM,heq,?_⟩
  intro low t _ bad hb
  obtain ⟨ε,hε,hbad,hr⟩ := hall (bottom p E) (variation low t p E M D) 0 bad hb
  refine ⟨ε,hε,hbad,?_⟩
  rw [array_rank]
  rw [smul_zero,add_zero] at hr
  rw [hr]
  congr 2
  ring

/-- Rank transfer for the actual first variation. The rank lower bound
only uses the displayed factorization through the projected derivative. -/
theorem projected_transfer {V W Z I J : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup I] [Module ℂ I] [FiniteDimensional ℂ I]
    [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J]
    (A B : V →ₗ[ℂ] W) (P : W →ₗ[ℂ] Z) (hP : P.comp A=0)
    (R : I →ₗ[ℂ] J) (u : I →ₗ[ℂ] ker A) (v : Z →ₗ[ℂ] J)
    (hR : R=v.comp (((P.comp B).comp (ker A).subtype).comp u))
    (hr : finrank ℂ (range R)=min (finrank ℂ (ker A)) (finrank ℂ W-finrank ℂ (range A)))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧ finrank ℂ (range (A+θ • B)) =
        min (finrank ℂ V) (finrank ℂ W) := by
  obtain ⟨θ,hθ,ha,h⟩ := projected_rank A B P hP bad hb
  let U := (P.comp B).comp (ker A).subtype
  have hu : finrank ℂ (range R) ≤ finrank ℂ (range U) := by
    rw [hR,range_comp]
    refine le_trans (Submodule.finrank_map_le _ _) (Submodule.finrank_mono ?_)
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,rfl⟩
  have hdim := finrank_range_add_finrank_ker A
  have hv := finrank_range_add_finrank_ker (A+θ • B)
  have hw := Submodule.finrank_le (range (A+θ • B))
  have hu' : finrank ℂ (range R) ≤ finrank ℂ (range ((P.comp B).comp (ker A).subtype)) := hu
  refine ⟨θ,hθ,ha,?_⟩
  omega
#print axioms both_orientations
#print axioms projected_transfer
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiProject.lean -/
/-! The projection on a path block before any change of basis. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Finset
noncomputable section
def pathImage (X : ℕ → ℕ → ℂ) (i j : ℕ) :=
  X i j + if j=0 then 0 else X (i+1) (j-1)
def projectAt (d : ℕ) (Y : ℕ → ℕ → ℂ) :=
  ∑ i ∈ range (d+1), (-1:ℂ)^i * Y i (d-i)

theorem project_at_congr {d : ℕ} {Y Z : ℕ → ℕ → ℂ}
    (h : ∀ i j, i+j=d → Y i j=Z i j) :
    projectAt d Y=projectAt d Z := by
  apply sum_congr rfl
  intro i hi
  rw [h i (d-i) (by have := mem_range.mp hi; omega)]

theorem project_at_path (d : ℕ) (X : ℕ → ℕ → ℂ) :
    projectAt d (pathImage X)=X 0 d := by
  let f (i : ℕ) := if i≤d then (-1:ℂ)^i * X i (d-i) else 0
  calc
    projectAt d (pathImage X) = ∑ i ∈ range (d+1), (f i - f (i+1)) := by
      apply sum_congr rfl
      intro i hi
      have hi' : i≤d := by have := mem_range.mp hi; omega
      simp only [pathImage, f, if_pos hi']
      by_cases he : i=d
      · subst i; simp
      rw [if_neg (show d-i≠0 by omega), if_pos (show i+1≤d by omega),
          show d-i-1=d-(i+1) by omega, pow_succ]
      ring
    _ = X 0 d := by
      rw [sum_range_sub']
      simp [f]

def endpointRepair (t : ℕ) (C V : ℕ → ℂ) (v : ℂ) (i j : ℕ) :=
  ((-1:ℂ)^(i+t)*C i) * v * V j

theorem project_endpoint (t d : ℕ) (C V : ℕ → ℂ) (x : ℂ) :
    projectAt d (endpointRepair t C V ((-1:ℂ)^t*x))=anti d C V * x := by
  unfold projectAt anti
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  have h (j : ℕ) : (-1:ℂ)^j * (-1:ℂ)^j=1 := by
    rw [← mul_pow]; simp
  unfold endpointRepair
  rw [pow_add]
  calc
    _ = ((-1:ℂ)^i*(-1:ℂ)^i)*((-1:ℂ)^t*(-1:ℂ)^t)*(C i * V (d-i) * x) := by ring
    _ = _ := by rw [h,h];ring

theorem anti_swap (d : ℕ) (C V : ℕ → ℂ) : anti d C V=anti d V C := by
  unfold anti
  rw [← sum_range_reflect (fun i => C i * V (d-i)) (d+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show d+1-1-i=d-i by omega,show d-(d-i)=i by omega,mul_comm]
#print axioms project_at_path
#print axioms project_endpoint
#print axioms anti_swap
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
namespace ResearchVerification.Friedland.RectH2.PathPencil
def Supported (l s:ℕ) (X:ℕ→ℕ→ℂ):Prop :=
  ∀ i j, l < i ∨ s ≤ j→X i j = 0
def PairKernel (l s:ℕ) (X:ℕ→ℕ→ℂ):Prop :=
  ∀ i, i < l→∀ j, j ≤ s →
    X i j + (if j=0 then 0 else X (i+1) (j-1)) = 0
theorem next_row {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) (hk:PairKernel l s X)
    {i:ℕ} (hi:i < l) (j:ℕ) :
    X (i+1) j = -X i (j+1):= by
  by_cases hj:j < s
  · have H:= hk i hi (j+1) (by omega)
    have hpos:j+1 ≠ 0:= by omega
    simp only [hpos,if_false,Nat.add_sub_cancel] at H
    linear_combination H
  · have ha:= hs (i+1) j (Or.inr (by omega))
    have hb:= hs i (j+1) (Or.inr (by omega))
    rw [ha,hb,neg_zero]
theorem alternating {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) (hk:PairKernel l s X) :
    ∀ i, i ≤ l→∀ j, X i j = (-1:ℂ)^i*X 0 (i+j):= by
  intro i
  induction i with
  | zero =>
    intro _ j
    simp
  | succ i ih =>
    intro hi j
    rw [next_row hs hk (show i < l by omega) j,
      ih (by omega) (j+1),pow_succ]
    rw [show i+(j+1)=i+1+j by omega]
    ring
theorem kernel_iff {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) :
    PairKernel l s X ↔
      ∃ Z:ℕ→ℂ, (∀ d, d < l ∨ s ≤ d→Z d=0) ∧
        ∀ i, i ≤ l→∀ j, X i j=(-1:ℂ)^i*Z (i+j):= by
  constructor
  · intro hk
    refine ⟨X 0,?_,alternating hs hk⟩
    intro d hd
    rcases hd with hd | hd
    · have H:= hk d hd 0 (Nat.zero_le _)
      simp at H
      have h:= alternating hs hk d (by omega) 0
      rw [H,Nat.add_zero] at h
      have hh:(-1:ℂ)^d*X 0 d=0:= h.symm
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))
    · exact hs 0 d (Or.inr hd)
  · rintro ⟨Z,hZ,hX⟩ i hi j _
    by_cases hj:j=0
    · subst j
      rw [hX i (by omega) 0,Nat.add_zero,hZ i (Or.inl hi)]
      simp
    · rw [if_neg hj,hX i (by omega) j,hX (i+1) (by omega) (j-1),
        show i+1+(j-1)=i+j by omega,pow_succ]
      ring
def paddedParameter (l s:ℕ) (z:Fin (s-l)→ℂ) (d:ℕ):ℂ :=
  if h:l ≤ d ∧ d < s then z ⟨d-l,by omega⟩ else 0
def lift (l s:ℕ) (z:Fin (s-l)→ℂ) (i j:ℕ):ℂ :=
  if i ≤ l then (-1:ℂ)^i*paddedParameter l s z (i+j) else 0
theorem lift_supported (l s:ℕ) (z:Fin (s-l)→ℂ) :
    Supported l s (lift l s z):= by
  intro i j h
  rcases h with hi | hj
  · simp [lift,not_le.mpr hi]
  · have hn:¬(l ≤ i+j ∧ i+j < s):= by omega
    simp [lift,paddedParameter,hn]
theorem lift_kernel (l s:ℕ) (z:Fin (s-l)→ℂ) :
    PairKernel l s (lift l s z):= by
  apply (kernel_iff (lift_supported l s z)).mpr
  refine ⟨paddedParameter l s z,?_,?_⟩
  · intro d hd
    have hn:¬(l ≤ d ∧ d < s):= by omega
    simp [paddedParameter,hn]
  · intro i hi j
    simp [lift,hi]
theorem lift_injective (l s:ℕ):Function.Injective (lift l s):= by
  intro z w h
  funext d
  have hd:l+(d:ℕ) < s:= by have H:= d.isLt; omega
  have he:l ≤ l+(d:ℕ) ∧ l+(d:ℕ) < s:= ⟨Nat.le_add_right _ _,hd⟩
  have H:= congrFun (congrFun h 0) (l+d.val)
  have hi:(⟨l+d.val-l,by omega⟩:Fin (s-l))=d:= by
    apply Fin.ext
    simp
  simpa [lift,paddedParameter,he,hi] using H
theorem exists_lift {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) (hk:PairKernel l s X) :
    ∃ z:Fin (s-l)→ℂ, lift l s z=X:= by
  obtain ⟨Z,hZ,hX⟩:= (kernel_iff hs).mp hk
  let z:Fin (s-l)→ℂ:= fun d => Z (l+d.val)
  refine ⟨z,?_⟩
  funext i j
  by_cases hi:i ≤ l
  · rw [hX i hi j]
    unfold lift
    rw [if_pos hi]
    by_cases h:l ≤ i+j ∧ i+j < s
    · have he:l+(i+j-l)=i+j:= by omega
      simp [paddedParameter,h,z,he]
    · have hh:i+j < l ∨ s ≤ i+j:= by omega
      rw [hZ _ hh]
      simp [paddedParameter,h]
  · have H:= hs i j (Or.inl (lt_of_not_ge hi))
    simp [lift,hi,H]
end ResearchVerification.Friedland.RectH2.PathPencil
end
section
namespace ResearchVerification.Friedland.RectH2.CanonicalMatrix
open scoped BigOperators
open PathPencil
abbrev In (l s:ℕ):= Fin (l+1) × Fin s
abbrev Out (l s:ℕ):= Fin l × Fin (s+1)
def pad (l s:ℕ) (x:In l s→ℂ) (i j:ℕ):ℂ :=
  if hi:i < l+1 then
    if hj:j < s then x (⟨i,hi⟩,⟨j,hj⟩) else 0
  else 0
theorem pad_supported (l s:ℕ) (x:In l s→ℂ) :
    Supported l s (pad l s x):= by
  intro i j h
  rcases h with h | h
  · have hi:¬ i < l+1:= by omega
    simp [pad,hi]
  · simp [pad,not_lt.mpr h]
theorem pad_at (l s:ℕ) (x:In l s→ℂ) (q:In l s) :
    pad l s x q.1.val q.2.val=x q:= by
  rcases q with ⟨i,j⟩
  simp [pad,i.isLt,j.isLt]
def pair (l s:ℕ):Matrix (Out l s) (In l s) ℂ :=
  fun u v =>
    (if v.1.val=u.1.val ∧ v.2.val=u.2.val then 1 else 0) +
    (if v.1.val=u.1.val+1 ∧ u.2.val=v.2.val+1 then 1 else 0)
theorem select_sum (l s i j:ℕ) (x:In l s→ℂ) :
    (∑ q:In l s, if q.1.val=i ∧ q.2.val=j then x q else 0)=pad l s x i j:= by
  classical
  by_cases hi:i < l+1
  · by_cases hj:j < s
    · let q₀:In l s:= (⟨i,hi⟩,⟨j,hj⟩)
      rw [Finset.sum_eq_single q₀]
      · simp [q₀,pad,hi,hj]
      · intro q _ hq
        have hne:¬(q.1.val=i ∧ q.2.val=j):= by
          intro h
          apply hq
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        simp [hne]
      · simp
    · rw [show pad l s x i j=0 by simp [pad,hi,hj]]
      apply Finset.sum_eq_zero
      intro q _
      have hne:q.2.val ≠ j:= by
        intro h
        apply hj
        rw [← h]
        exact q.2.isLt
      simp [hne]
  · rw [show pad l s x i j=0 by simp [pad,hi]]
    apply Finset.sum_eq_zero
    intro q _
    have hne:q.1.val ≠ i:= by
      intro h
      apply hi
      rw [← h]
      exact q.1.isLt
    simp [hne]
theorem action (l s:ℕ) (x:In l s→ℂ) (u:Out l s) :
    (pair l s).mulVec x u=pad l s x u.1.val u.2.val+
      (if u.2.val=0 then 0 else pad l s x (u.1.val+1) (u.2.val-1)):= by
  classical
  change (∑ q:In l s, ((if q.1.val=u.1.val ∧ q.2.val=u.2.val then 1 else 0)+
    (if q.1.val=u.1.val+1 ∧ u.2.val=q.2.val+1 then 1 else 0))*x q)=_
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  rw [select_sum]
  by_cases hj:u.2.val=0
  · rw [if_pos hj]
    congr 1
    apply Finset.sum_eq_zero
    intro q _
    have hn:u.2.val ≠ q.2.val+1:= by omega
    simp [hn]
  · rw [if_neg hj]
    congr 1
    calc
      _ = ∑ q:In l s, if q.1.val=u.1.val+1 ∧ q.2.val=u.2.val-1 then x q else 0:= by
        apply Finset.sum_congr rfl
        intro q _
        have he:(u.2.val=q.2.val+1) ↔ (q.2.val=u.2.val-1):= by omega
        simp only [he]
      _ = _:= select_sum l s _ _ x
theorem kernel_iff (l s:ℕ) (x:In l s→ℂ) :
    (pair l s).mulVec x=0 ↔ PairKernel l s (pad l s x):= by
  constructor
  · intro h i hi j hj
    have H:= congrFun h (⟨i,hi⟩,⟨j,by omega⟩)
    rw [action] at H
    exact H
  · intro h
    funext u
    rw [action]
    exact h u.1.val u.1.isLt u.2.val (by have H:= u.2.isLt; omega)
theorem actual_kernel_parameters (l s:ℕ) (x:In l s→ℂ)
    (h:(pair l s).mulVec x=0) :
    ∃ z:Fin (s-l)→ℂ, ∀ i j, pad l s x i j=lift l s z i j:= by
  obtain ⟨z,hz⟩:= exists_lift (pad_supported l s x) ((kernel_iff l s x).mp h)
  refine ⟨z,?_⟩
  intro i j
  exact (congrFun (congrFun hz i) j).symm
end ResearchVerification.Friedland.RectH2.CanonicalMatrix
end
section
namespace ResearchVerification.Friedland.RectH2.PathDimensions
open Module CanonicalMatrix PathPencil
def finiteLift (l s:ℕ) (z:Fin (s-l)→ℂ):In l s→ℂ :=
  fun q => lift l s z q.1.val q.2.val
theorem pad_finiteLift (l s:ℕ) (z:Fin (s-l)→ℂ) :
    pad l s (finiteLift l s z)=lift l s z:= by
  funext i j
  by_cases hi:i < l+1
  · by_cases hj:j < s
    · simp [pad,finiteLift,hi,hj]
    · have H:= lift_supported l s z i j (Or.inr (le_of_not_gt hj))
      simp [pad,hi,hj,H]
  · have H:= lift_supported l s z i j (Or.inl (by omega))
    simp [pad,hi,H]
theorem finiteLift_kernel (l s:ℕ) (z:Fin (s-l)→ℂ) :
    (pair l s).mulVec (finiteLift l s z)=0:= by
  apply (CanonicalMatrix.kernel_iff l s _).mpr
  rw [pad_finiteLift]
  exact lift_kernel l s z
noncomputable def toKernel (l s:ℕ) :
    (Fin (s-l)→ℂ) →ₗ[ℂ] LinearMap.ker (pair l s).mulVecLin where
  toFun z:= ⟨finiteLift l s z,LinearMap.mem_ker.mpr (finiteLift_kernel l s z)⟩
  map_add' z w:= by
    apply Subtype.ext
    funext q
    change lift l s (z+w) q.1.val q.2.val =
      lift l s z q.1.val q.2.val+lift l s w q.1.val q.2.val
    unfold lift paddedParameter
    by_cases hi:q.1.val ≤ l
    · by_cases hj:l ≤ q.1.val+q.2.val ∧ q.1.val+q.2.val < s
      · simp [hi,hj,mul_add]
      · simp [hi,hj]
    · simp [hi]
  map_smul' c z:= by
    apply Subtype.ext
    funext q
    change lift l s (c • z) q.1.val q.2.val =
      c*lift l s z q.1.val q.2.val
    unfold lift paddedParameter
    by_cases hi:q.1.val ≤ l
    · by_cases hj:l ≤ q.1.val+q.2.val ∧ q.1.val+q.2.val < s
      · simp [hi,hj]; ring
      · simp [hi,hj]
    · simp [hi]
theorem toKernel_bijective (l s:ℕ) :
    Function.Bijective (toKernel l s):= by
  constructor
  · intro z w h
    have hf:finiteLift l s z=finiteLift l s w:= congrArg Subtype.val h
    have hp:= congrArg (pad l s) hf
    simp only [pad_finiteLift] at hp
    exact lift_injective l s hp
  · intro x
    have hk:(pair l s).mulVec x.val=0:= LinearMap.mem_ker.mp x.property
    obtain ⟨z,hz⟩:= exists_lift (pad_supported l s x.val)
      ((CanonicalMatrix.kernel_iff l s x.val).mp hk)
    refine ⟨z,Subtype.ext ?_⟩
    funext q
    change lift l s z q.1.val q.2.val=x.val q
    rw [hz,pad_at]
noncomputable def finiteKernelEquiv (l s:ℕ) :
    (Fin (s-l)→ℂ) ≃ₗ[ℂ] LinearMap.ker (pair l s).mulVecLin :=
  LinearEquiv.ofBijective (toKernel l s) (toKernel_bijective l s)
theorem kernel_dimension (l s:ℕ) :
    finrank ℂ (LinearMap.ker (pair l s).mulVecLin)=s-l:= by
  rw [← (finiteKernelEquiv l s).finrank_eq]
  simp [Module.finrank_fintype_fun_eq_card]
section SecondaryCoordinates
open scoped BigOperators
end SecondaryCoordinates
end ResearchVerification.Friedland.RectH2.PathDimensions
end

section
/- PathProjection.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathPencil PathDimensions LinearMap Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {l s d t : ℕ}
def zeroOut (Y : Out l s → ℂ) (i j : ℕ) :=
  if hi : i< l then if hj : j≤ s then Y (⟨i,hi⟩,⟨j,by omega⟩) else 0 else 0

def readDiag (l s d : ℕ) : (Out l s → ℂ) →ₗ[ℂ] ℂ where
  toFun Y := projectAt d (zeroOut Y)
  map_add' Y Z := by
    have h i j : zeroOut (Y+Z) i j=zeroOut Y i j+zeroOut Z i j := by
      simp only [zeroOut];split_ifs <;> simp
    simp only [projectAt,h,mul_add,sum_add_distrib]
  map_smul' a Y := by
    have h i j : zeroOut (a • Y) i j=a*zeroOut Y i j := by
      simp only [zeroOut];split_ifs <;> simp
    simp only [projectAt,h,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intros
    ring

theorem read_kills (hs : s≤ d) (hl : d< l) :
    (readDiag l s d).comp (pair l s).mulVecLin=0 := by
  apply LinearMap.ext
  intro X
  change projectAt d (zeroOut ((pair l s).mulVec X))=0
  calc
    _ = projectAt d (pathImage (pad l s X)) := by
      apply project_at_congr
      intro i j hij
      have hi : i< l := by omega
      unfold zeroOut
      rw [dif_pos hi]
      by_cases hj : j≤ s
      · rw [dif_pos hj,action];rfl
      rw [dif_neg hj,pathImage,if_neg (show j≠0 by omega)]
      rw [pad_supported l s X i j (Or.inr (by omega)),
          pad_supported l s X (i+1) (j-1) (Or.inr (by omega)),zero_add]
    _ = 0 := (project_at_path d (pad l s X)).trans
      (pad_supported l s X 0 d (Or.inr hs))

def gapOne (t : ℕ) : ℂ →ₗ[ℂ] ker (pair t (t+1)).mulVecLin :=
  (toKernel t (t+1)).comp (LinearMap.pi fun _ => LinearMap.id)
theorem endpoint_values (x : ℂ) (j : Fin (t+1)) :
    (gapOne t x).val (Fin.last t,j)=if j.val=0 then (-1:ℂ)^t*x else 0 := by
  change lift t (t+1) (fun _ => x) t j.val = _
  unfold lift paddedParameter
  by_cases h : j.val=0
  · simp [h]
  simp [h]

def deltaBlock (l s t : ℕ) (C V : ℕ → ℂ) :
    (In t (t+1) → ℂ) →ₗ[ℂ] (Out l s → ℂ) where
  toFun X u := endpointRepair t C V (X (Fin.last t,0)) u.1.val u.2.val
  map_add' X Y := by
    funext u
    simp only [Pi.add_apply, endpointRepair]; ring
  map_smul' a X := by
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,endpointRepair];ring

theorem projected_delta (hl : d< l) (t : ℕ) (C V : ℕ → ℂ)
    (hV : ∀ j, s< j → V j=0) (x : ℂ) :
    readDiag l s d (deltaBlock l s t C V (gapOne t x).val)=anti d C V*x := by
  change projectAt d (zeroOut _) = _
  refine Eq.trans (project_at_congr ?_) (project_endpoint t d C V x)
  intro i j hij
  unfold zeroOut
  rw [dif_pos (show i< l by omega)]
  by_cases hj : j≤ s
  · rw [dif_pos hj]
    change endpointRepair t C V ((gapOne t x).val (Fin.last t,0)) i j = _
    simp [endpoint_values]
  rw [dif_neg hj,endpointRepair,hV j (by omega),mul_zero]

#print axioms read_kills
#print axioms endpoint_values
#print axioms projected_delta
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathEntries.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathPencil LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Physical order is always left endpoint, right terminal column. -/
def sample (l s t d : ℕ) (C V : ℕ → ℂ) (x : ℂ) :=
  readDiag l s d (deltaBlock l s t C V (gapOne t x).val)

theorem sample_sum {ι : Type} [Fintype ι] {l s d : ℕ}
    (hl : d< l) (t : ℕ) (C V : ι → ℕ → ℂ) (hV : ∀ a j, s< j → V a j=0)
    (x : ι → ℂ) :
    readDiag l s d (∑ a, deltaBlock l s t (C a) (V a) (gapOne t (x a)).val)=
      ∑ a, anti d (C a) (V a)*x a := by
  rw [map_sum]
  exact sum_congr rfl fun a _ => projected_delta hl t _ _ (hV a) _

def longSample (low : Bool) (t : ℕ) (a b c z x : ℂ) :=
  if low then sample t (t-1) t (t-1) (lowC t z) (lowV a b c) x
  else sample (t+2) (t+1) t (t+1) (highC a b c) (highV t z) x

def shortSample (low second : Bool) (t : ℕ) (a b c ε x y z u : ℂ) :=
  if low then sample (t+1) (t-1) t (if second then t else t-1)
    (tailV t a b c ε) (lowV x y z) u
  else sample (t+2) t t (if second then t+1 else t) (highC x y z) (tailV t a b c ε) u

def middleSample (low : Bool) (t : ℕ) (a b c ε z u : ℂ) :=
  if low then sample (t+1) t t t (tailV t a b c ε) (pulse t z) u
  else sample (t+1) t t t (pulse t z) (tailV t a b c ε) u

theorem low_support (t : ℕ) (ht : 3≤ t) (x y z : ℂ) (j : ℕ) (hj : t-1< j) :
    lowV x y z j=0 := by
  simp [lowV,pulse,show j≠2 by omega,show j≠1 by omega,show j≠0 by omega]
theorem tail_support (t : ℕ) (a b c ε : ℂ) (j : ℕ) (hj : t< j) :
    tailV t a b c ε j=0 := by
  simp [tailV,pulse,show j≠t-1 by omega,show j≠t by omega,show j≠0 by omega]

theorem long_sample (low : Bool) (t : ℕ) (ht : 3≤ t) (a b c z x : ℂ) :
    longSample low t a b c z x=longEntry low t a b c z*x := by
  cases low <;> simp only [longSample, Bool.false_eq_true,if_false,if_true,sample,longEntry]
  · apply projected_delta (by omega)
    intro j hj
    simp [highV,pulse,show j≠t-2 by omega,show j≠t-3 by omega,show j≠t by omega]
  · rw [anti_swap]
    exact projected_delta (by omega) t _ _ (low_support t ht a b c) x

theorem short_sample (low second : Bool) (t : ℕ) (ht : 3≤ t) (a b c ε x y z u : ℂ) :
    shortSample low second t a b c ε x y z u=shortEntry low second t a b c ε x y z*u := by
  cases low <;> simp only [shortSample, Bool.false_eq_true,if_false,if_true,sample,shortEntry]
  · exact projected_delta (by split <;> omega) t _ _ (tail_support t a b c ε) u
  · rw [anti_swap]
    exact projected_delta (by split <;> omega) t _ _ (low_support t ht x y z) u

theorem middle_sample (low : Bool) (t : ℕ) (a b c ε z u : ℂ) :
    middleSample low t a b c ε z u=anti t (pulse t z) (tailV t a b c ε)*u := by
  cases low <;> simp only [middleSample, Bool.false_eq_true,if_false,if_true,sample]
  · exact projected_delta (by omega) t _ _ (tail_support t a b c ε) u
  · rw [anti_swap]
    apply projected_delta (by omega)
    intro j hj
    simp [pulse,show j≠t by omega]

#print axioms sample_sum
#print axioms long_sample
#print axioms short_sample
#print axioms middle_sample
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathCoker.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathDimensions Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000

def allDiag (l s : ℕ) : (Out l s → ℂ) →ₗ[ℂ] (Fin (l-s) → ℂ) :=
  LinearMap.pi fun j => readDiag l s (s+j.val)

def firstColumn (l s : ℕ) (z : Fin (l-s) → ℂ) (q : Out l s) :=
  if h : s ≤ q.1.val ∧ q.2.val=0 then
    (-1:ℂ)^q.1.val * z ⟨q.1.val-s,by omega⟩ else 0

theorem diag_right_inverse (l s : ℕ) (z : Fin (l-s) → ℂ) :
    allDiag l s (firstColumn l s z)=z := by
  funext j
  let d := s+j.val
  have hd : d < l := by unfold d; omega
  have hs : s≤d := by unfold d; omega
  change projectAt d (zeroOut (firstColumn l s z))=z j
  unfold projectAt
  rw [sum_eq_single d]
  · rw [Nat.sub_self,zeroOut,dif_pos hd,dif_pos (Nat.zero_le _)]
    have hh : (⟨d-s,by omega⟩ : Fin (l-s))=j := Fin.ext (show d-s=j.val by unfold d;omega)
    simp only [firstColumn,hs, and_self,dif_pos trivial,hh]
    rw [← mul_assoc,← mul_pow];simp
  · intro i hi hn
    have hi' := mem_range.mp hi
    rw [zeroOut,dif_pos (show i < l by omega)]
    by_cases h : d-i ≤ s
    · rw [dif_pos h]
      simp [firstColumn,show d-i≠0 by omega]
    rw [dif_neg h,mul_zero]
  · simp

theorem diag_exact (l s : ℕ) :
    LinearMap.range (pair l s).mulVecLin=ker (allDiag l s) := by
  have ha : Function.Surjective (allDiag l s) := fun z => ⟨_,diag_right_inverse l s z⟩
  have sub : LinearMap.range (pair l s).mulVecLin ≤ ker (allDiag l s) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ker]
    funext j
    have h := read_kills (l:=l) (s:=s) (d:=s+j.val) (by omega) (by omega)
    exact DFunLike.congr_fun h x
  apply Submodule.eq_of_le_of_finrank_eq sub
  have h := finrank_range_add_finrank_ker (pair l s).mulVecLin
  have h' := finrank_range_add_finrank_ker (allDiag l s)
  rw [kernel_dimension] at h
  rw [range_eq_top.mpr ha,finrank_top] at h'
  simp only [In,Out,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at h h'
  rw [Nat.add_mul,one_mul] at h
  rw [Nat.mul_add,mul_one] at h'
  have arithmetic (R K : ℕ) (u : R+(s-l)=l*s+s) (v : l-s+K=l*s+l) : R=K := by omega
  exact arithmetic _ _ h h'

#print axioms diag_right_inverse
#print axioms diag_exact
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- ProjectedArray.lean -/
/-! Use the physical path lengths, signed endpoint, and projected outputs in
the combined rank statement. Coefficients are contracted with a row of the
input before applying the corresponding scalar path operation. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000
variable {n N F H k w d : ℕ}
abbrev Rows (n H w d : ℕ) := (Table (2*w) H × Table n H) × Row d

def physical (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) : Rows n (H+1) w d :=
  ((fun rj => ∑ i, shortSample low (isSecond rj.1) t (M (firstId rj.1) i)
      (M (secondId rj.1) i) (fill D rj.1 i) ε (coeff₀ p E x i rj.2)
      (coeff₁ p E (atRow x.1 i) rj.2) (x.1 (i,rj.2)) 1,
    fun ij => longSample low t (coeff₀ p E x ij.1 ij.2)
      (coeff₁ p E (atRow x.1 ij.1) ij.2) (x.1 ij) (p.l ij.1) 1),
    fun r => ∑ i, middleSample low t
      (if h : r.val < w then M ⟨r.val,by omega⟩ i else 0)
      (if h : r.val < w then M ⟨r.val+w,by omega⟩ i else 0)
      (D r i) ε (x.1 (i,Fin.last H)) 1)

theorem physical_eq (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (he : ∀ z, leading p *ᵥ E z=z.1)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    physical low t p E M D ε x = arrayMap low t p E M D ε x := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    rcases rj with ⟨r,j⟩
    rw [actual_short low t ht,short_path low t ht]
    simp only [physical,short_sample low _ t ht,mul_one]
  · funext ij
    rcases ij with ⟨i,j⟩
    have h := congrFun (actual_long low t ht p E M D he ε x i) j
    simp only [physical,long_sample low t ht,mul_one]
    exact h.symm
  · funext r
    rw [actual_middle low t ht p E M D ε x r
      (fun i => if h : r.val < w then M ⟨r.val,by omega⟩ i else 0)
      (fun i => if h : r.val < w then M ⟨r.val+w,by omega⟩ i else 0)]
    simp only [physical,middle_sample,mul_one]

theorem physical_rank (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (E : BasisMap f k ((h-1)+1))
      (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (low : Bool) (t : ℕ), 3≤t → ∀ bad : Set ℂ, bad.Finite →
        ∃ (ε : ℂ) (R : Source n ((h-1)+1) k →ₗ[ℂ] Rows n ((h-1)+1) w (e*w)),
          ε≠0 ∧ ε∉bad ∧ (∀ x, R x = physical low t p E M D ε x) ∧
          finrank ℂ (range R) = min ((h+k)*n) (h*n+2*h*w+e*w) := by
  obtain ⟨p,E,M,D,hi,hu,hm,hker,hE,hall⟩ := both_orientations h k n w e he hk hw hk' hn'
  refine ⟨p,E,M,D,hi,hu,hm,hker,hE,?_⟩
  intro low t ht bad hb
  obtain ⟨ε,hε,ha,hr⟩ := hall low t ht bad hb
  exact ⟨ε,arrayMap low t p E M D ε,hε,ha,
    fun x => (physical_eq low t ht p E hE M D ε x).symm,hr⟩
#print axioms physical_eq
#print axioms physical_rank
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathSizes.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000
variable {V W V' W' : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

def replicateMap (ι : Type) (A : V →ₗ[ℂ] W) : (ι → V) →ₗ[ℂ] (ι → W) :=
  LinearMap.pi fun i => A.comp (LinearMap.proj i)

def kerRep (ι : Type) (A : V →ₗ[ℂ] W) : ker (replicateMap ι A) ≃ₗ[ℂ] (ι → ker A) where
  toFun x i := ⟨x.val i,mem_ker.mpr (congrFun (mem_ker.mp x.property) i)⟩
  invFun z := ⟨fun i => (z i).val,mem_ker.mpr (funext fun i => mem_ker.mp (z i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kerPair (A : V →ₗ[ℂ] W) (B : V' →ₗ[ℂ] W') :
    ker (A.prodMap B) ≃ₗ[ℂ] (ker A × ker B) where
  toFun x := (⟨x.val.1,mem_ker.mpr (congrArg Prod.fst (mem_ker.mp x.property))⟩,
    ⟨x.val.2,mem_ker.mpr (congrArg Prod.snd (mem_ker.mp x.property))⟩)
  invFun z := ⟨(z.1.val,z.2.val),mem_ker.mpr
    (Prod.ext (mem_ker.mp z.1.property) (mem_ker.mp z.2.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Counts (A : V →ₗ[ℂ] W) (k c : ℕ) :=
  finrank ℂ (ker A)=k ∧ finrank ℂ W+k=finrank ℂ V+c

theorem pair_counts (l s : ℕ) : Counts (pair l s).mulVecLin (s-l) (l-s) := by
  refine ⟨kernel_dimension l s,?_⟩
  simp only [In,Out,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_add,Nat.add_mul,mul_one,one_mul]
  omega

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
variable {A : V →ₗ[ℂ] W} {B : V' →ₗ[ℂ] W'} {k c k' c' : ℕ}

theorem Counts.join (ha : Counts A k c) (hb : Counts B k' c') :
    Counts (A.prodMap B) (k+k') (c+c') := by
  rcases ha with ⟨h,h'⟩
  rcases hb with ⟨g,g'⟩
  constructor
  · rw [(kerPair A B).finrank_eq,finrank_prod,h,g]
  · rw [finrank_prod,finrank_prod];omega

theorem Counts.many (ha : Counts A k c) (ι : Type) [Fintype ι] :
    Counts (replicateMap ι A) (Fintype.card ι*k) (Fintype.card ι*c) := by
  constructor
  · rw [(kerRep ι A).finrank_eq,finrank_pi_fintype,ha.1];simp
  · simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rw [← Nat.mul_add,← Nat.mul_add,ha.2]

omit [FiniteDimensional ℂ W] in
theorem Counts.ranks (ha : Counts A k c) :
    finrank ℂ (ker A)=k ∧ finrank ℂ W-finrank ℂ (LinearMap.range A)=c := by
  have h := finrank_range_add_finrank_ker A
  rcases ha with ⟨h1,h2⟩
  exact ⟨h1,by omega⟩

#print axioms pair_counts
#print axioms Counts.join
#print axioms Counts.many
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathFamily.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 2400000

def longS (low : Bool) (t : ℕ) := if low then t-1 else t+1
def shortS (low : Bool) (t : ℕ) := if low then t-1 else t
def donor (n h k t : ℕ) :=
  (replicateMap (Fin n × Fin h) (pair t (t+1)).mulVecLin).prodMap
    (replicateMap (Fin n × Fin k) (pair t (t+1)).mulVecLin)
def receivers (n h w d a b t : ℕ) :=
  ((replicateMap (Fin w × Fin h) (pair (a+2) a).mulVecLin).prodMap
    (replicateMap (Fin n × Fin h) (pair (b+1) b).mulVecLin)).prodMap
    (replicateMap (Fin d) (pair (t+1) t).mulVecLin)
/-- The two balanced subfamilies have different lengths in LOW. -/
def balanced (low : Bool) (n h k w e t : ℕ) :=
  let u := if low then t else t+1
  let v := if low then t+1 else t
  (replicateMap (Fin n × Fin e) (pair u u).mulVecLin).prodMap
    (replicateMap (Fin w × Fin (h+k)) (pair v v).mulVecLin)

def family (low : Bool) (n h k w e t : ℕ) :=
  ((donor n h k t).prodMap
    (receivers n h w (e*w) (shortS low t) (longS low t) t)).prodMap
    (balanced low n h k w e t)

theorem donor_counts (n h k t : ℕ) :
    Counts (donor n h k t) ((h+k)*n) 0 := by
  have x : Counts (pair t (t+1)).mulVecLin 1 0 := by
    simpa using pair_counts t (t+1)
  have z := (x.many (Fin n × Fin h)).join (x.many (Fin n × Fin k))
  simp only [Fintype.card_prod,Fintype.card_fin,mul_one,mul_zero,add_zero] at z
  rw [show (h+k)*n=n*h+n*k by ring]
  exact z

theorem receiver_counts (n h w d a b t : ℕ) :
    Counts (receivers n h w d a b t) 0 (h*n+2*h*w+d) := by
  have one (s : ℕ) : Counts (pair (s+1) s).mulVecLin 0 1 := by
    simpa using pair_counts (s+1) s
  have two : Counts (pair (a+2) a).mulVecLin 0 2 := by
    simpa using pair_counts (a+2) a
  have z := ((two.many (Fin w × Fin h)).join ((one b).many (Fin n × Fin h))).join
    ((one t).many (Fin d))
  simp only [Fintype.card_prod,Fintype.card_fin,mul_one,mul_zero,add_zero] at z
  rw [show h*n+2*h*w+d=w*h*2+n*h+d by ring]
  exact z

theorem balanced_counts (low : Bool) (n h k w e t : ℕ) :
    Counts (balanced low n h k w e t) 0 0 := by
  have sq (s : ℕ) : Counts (pair s s).mulVecLin 0 0 := by simpa using pair_counts s s
  have z := ((sq (if low then t else t+1)).many (Fin n × Fin e)).join
    ((sq (if low then t+1 else t)).many (Fin w × Fin (h+k)))
  simp only [mul_zero,add_zero] at z
  exact z

theorem family_counts (low : Bool) (n h k w e t : ℕ) :
    Counts (family low n h k w e t) ((h+k)*n) (h*n+2*h*w+e*w) := by
  have z := ((donor_counts n h k t).join
    (receiver_counts n h w (e*w) (shortS low t) (longS low t) t)).join
      (balanced_counts low n h k w e t)
  simp only [zero_add,add_zero] at z
  exact z
#print axioms family_counts
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathMaps.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

abbrev domOf {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (_ : V →ₗ[ℂ] W) := V
abbrev codOf {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (_ : V →ₗ[ℂ] W) := W
def spread (t : ℕ) := (ker (pair t (t+1)).mulVecLin).subtype.comp (gapOne t)
def put (low : Bool) (n h k w e t : ℕ) :
    Source n h k →ₗ[ℂ] domOf (family low n h k w e t) :=
  (((replicateMap (Fin n × Fin h) (spread t)).prodMap
    (replicateMap (Fin n × Fin k) (spread t))).prod 0).prod 0
theorem put_ker (low : Bool) (n h k w e t : ℕ) (x : Source n h k) :
    put low n h k w e t x ∈ ker (family low n h k w e t) := by
  rw [mem_ker]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · exact funext fun i => mem_ker.mp (gapOne t (x.1 i)).property
  · exact funext fun i => mem_ker.mp (gapOne t (x.2 i)).property
  · exact map_zero (receivers n h w (e*w) (shortS low t) (longS low t) t)
  · exact map_zero (balanced low n h k w e t)

def shortId {w : ℕ} (r : Fin (2*w)) : Fin w := ⟨(firstId r).val,first_small r⟩
def shortD (a : ℕ) (second : Bool) := if second then a+1 else a

def collect (n h w d a b t : ℕ) :
    codOf (receivers n h w d a b t) →ₗ[ℂ] Rows n h w d :=
  let sh : ((Fin w × Fin h) → Out (a+2) a → ℂ) →ₗ[ℂ] Table (2*w) h :=
    LinearMap.pi fun rj => (readDiag (a+2) a (shortD a (isSecond rj.1))).comp
      (LinearMap.proj (shortId rj.1,rj.2))
  (sh.prodMap (replicateMap (Fin n × Fin h) (readDiag (b+1) b b))).prodMap
    (replicateMap (Fin d) (readDiag (t+1) t t))

theorem collect_zero (n h w d a b t : ℕ) (X : domOf (receivers n h w d a b t)) :
    collect n h w d a b t (receivers n h w d a b t X) = 0 := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    have h' := read_kills (l:=a+2) (s:=a) (d:=shortD a (isSecond rj.1))
      (by unfold shortD; split <;> omega) (by unfold shortD;split <;> omega)
    exact DFunLike.congr_fun h' (X.1.1 (shortId rj.1,rj.2))
  · funext ij
    exact DFunLike.congr_fun (read_kills (l:=b+1) (s:=b) (d:=b) le_rfl (by omega)) (X.1.2 ij)
  · funext r
    exact DFunLike.congr_fun (read_kills (l:=t+1) (s:=t) (d:=t) le_rfl (by omega)) (X.2 r)

def project (low : Bool) (n h k w e t : ℕ) :
    codOf (family low n h k w e t) →ₗ[ℂ] Rows n h w (e*w) :=
  (collect n h w (e*w) (shortS low t) (longS low t) t).comp
    ((LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _))

theorem project_zero (low : Bool) (n h k w e t : ℕ) :
    (project low n h k w e t).comp (family low n h k w e t) = 0 := by
  apply LinearMap.ext
  intro X
  exact collect_zero n h w (e*w) (shortS low t) (longS low t) t X.1.2

#print axioms put_ker
#print axioms project_zero
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathOutputs.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n N F H k w d : ℕ}

def rawLong (low : Bool) (t : ℕ) (a b c z : ℂ) :=
  deltaBlock (longS low t + 1) (longS low t) t
    (if low then lowC t z else highC a b c) (if low then lowV a b c else highV t z)
    (gapOne t 1).val

def rawShort (low : Bool) (t : ℕ) (a b c ε x y z : ℂ) :=
  deltaBlock (shortS low t + 2) (shortS low t) t
    (if low then tailV t a b c ε else highC x y z)
    (if low then lowV x y z else tailV t a b c ε) (gapOne t 1).val

def rawMiddle (low : Bool) (t : ℕ) (a b c ε z : ℂ) :=
  deltaBlock (t+1) t t (if low then tailV t a b c ε else pulse t z)
    (if low then pulse t z else tailV t a b c ε) (gapOne t 1).val

theorem long_read (low : Bool) (t : ℕ) (ht : 3≤t) (a b c z : ℂ) :
    readDiag _ _ (longS low t) (rawLong low t a b c z) = longSample low t a b c z 1 := by
  cases low
  · rfl
  · cases t with
    | zero => omega
    | succ m => rfl

theorem short_read (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    readDiag _ _ (shortD (shortS low t) second) (rawShort low t a b c ε x y z) =
      shortSample low second t a b c ε x y z 1 := by
  cases low
  · rfl
  · cases t with
    | zero => omega
    | succ m => rfl

theorem middle_read (low : Bool) (t : ℕ) (a b c ε z : ℂ) :
    readDiag _ _ t (rawMiddle low t a b c ε z) = middleSample low t a b c ε z 1 := by
  cases low <;> rfl

def leftId {w : ℕ} (r : Fin w) : Fin (2*w) := ⟨r.val,by omega⟩
def rightId {w : ℕ} (r : Fin w) : Fin (2*w) := ⟨r.val+w,by omega⟩
theorem left_short (r : Fin (2*w)) : leftId (shortId r)=firstId r := rfl
theorem right_short (r : Fin (2*w)) : rightId (shortId r)=secondId r := rfl

def rawOutputs (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    codOf (receivers n (H+1) w d (shortS low t) (longS low t) t) :=
  ((fun rj => ∑ i, rawShort low t (M (leftId rj.1) i) (M (rightId rj.1) i)
      (if h : rj.1.val < d then D ⟨rj.1.val,h⟩ i else 0) ε
      (coeff₀ p E x i rj.2) (coeff₁ p E (atRow x.1 i) rj.2) (x.1 (i,rj.2)),
    fun ij => rawLong low t (coeff₀ p E x ij.1 ij.2)
      (coeff₁ p E (atRow x.1 ij.1) ij.2) (x.1 ij) (p.l ij.1)),
    fun r => ∑ i, rawMiddle low t
      (if h : r.val < w then M ⟨r.val,by omega⟩ i else 0)
      (if h : r.val < w then M ⟨r.val+w,by omega⟩ i else 0)
      (D r i) ε (x.1 (i,Fin.last H)))

theorem raw_read (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    collect n (H+1) w d (shortS low t) (longS low t) t (rawOutputs low t p E M D ε x)=
      physical low t p E M D ε x := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    change readDiag _ _ (shortD (shortS low t) (isSecond rj.1))
      ((rawOutputs low t p E M D ε x).1.1 (shortId rj.1,rj.2)) = _
    simp only [rawOutputs,map_sum,short_read low _ t ht,physical,left_short,right_short]
    rfl
  · funext ij
    exact long_read low t ht _ _ _ _
  · funext r
    change readDiag _ _ t ((rawOutputs low t p E M D ε x).2 r) = _
    simp only [rawOutputs,map_sum,middle_read,physical]
#print axioms raw_read
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathLift.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Module LinearMap
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
variable {n h k w e t : ℕ} {low : Bool}

abbrev Domain (low : Bool) (n h k w e t : ℕ) := domOf (family low n h k w e t)
abbrev Target (low : Bool) (n h k w e t : ℕ) := codOf (family low n h k w e t)

def endpoint (t : ℕ) : (CanonicalMatrix.In t (t+1) → ℂ) →ₗ[ℂ] ℂ :=
  ((-1:ℂ)^t) • LinearMap.proj (Fin.last t,0)
theorem endpoint_spread (t : ℕ) (x : ℂ) : endpoint t (spread t x)=x := by
  change (-1:ℂ)^t*(gapOne t x).val (Fin.last t,0)=x
  rw [endpoint_values]
  simp only [Fin.val_zero,if_true,← mul_assoc,← mul_pow]
  simp

def extract (low : Bool) (n h k w e t : ℕ) : Domain low n h k w e t →ₗ[ℂ] Source n h k :=
  ((replicateMap (Fin n × Fin h) (endpoint t)).prodMap
    (replicateMap (Fin n × Fin k) (endpoint t))).comp
    ((LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _))
theorem extract_put (x : Source n h k) :
    extract low n h k w e t (put low n h k w e t x)=x := by
  exact Prod.ext (funext fun i => endpoint_spread t (x.1 i))
    (funext fun i => endpoint_spread t (x.2 i))

theorem full_pencil
    (B : Domain low n h k w e t →ₗ[ℂ] Target low n h k w e t)
    (R : Source n h k →ₗ[ℂ] Rows n h w (e*w))
    (hB : ∀ x, project low n h k w e t (B (put low n h k w e t x))=R x)
    (hr : finrank ℂ (range R)=min ((h+k)*n) (h*n+2*h*w+e*w))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
      finrank ℂ (range (family low n h k w e t + θ • B)) =
        min (finrank ℂ (Domain low n h k w e t)) (finrank ℂ (Target low n h k w e t)) := by
  let u := (put low n h k w e t).codRestrict _ (put_ker low n h k w e t)
  have hc := (family_counts low n h k w e t).ranks
  apply projected_transfer _ B _ (project_zero low n h k w e t) R u LinearMap.id _ _ bad hb
  · exact LinearMap.ext fun x => (hB x).symm
  · rw [hc.1,hc.2]
    exact hr

#print axioms extract_put
#print axioms full_pencil
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- PathConstruction.lean -/
/-! In both orientations, prescribe the unprojected entries of the
additional direction on each basis column of the donor space. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {ι : Type} {n N F H k w e : ℕ}

def outputs (low : Bool) (t e : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) : Target low n (H+1) k w e t :=
  ((0,rawOutputs low t p E M D ε x),0)

def direction (low : Bool) (t e : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k)) :
    Domain low n (H+1) k w e t →ₗ[ℂ] Target low n (H+1) k w e t :=
  (b.constr ℂ (fun i => outputs low t e p E M D ε (b i))).comp (extract low n (H+1) k w e t)

theorem column (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k)) (i : ι) :
    direction low t e p E M D ε b (put low n (H+1) k w e t (b i))=outputs low t e p E M D ε (b i) := by
  rw [direction,LinearMap.comp_apply,extract_put,Basis.constr_basis]

theorem compressed (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (he : ∀ z, leading p *ᵥ E z=z.1)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k)) :
    (project low n (H+1) k w e t).comp
      ((direction low t e p E M D ε b).comp (put low n (H+1) k w e t)) =
      arrayMap low t p E M D ε := by
  apply b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,column]
  exact (raw_read low t ht p E M D ε (b i)).trans (physical_eq low t ht p E he M D ε (b i))

theorem unbalanced (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (E : BasisMap f k ((h-1)+1))
      (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (low : Bool) (t : ℕ), 3≤t → ∀ bad : Set ℂ, bad.Finite →
        ∃ ε : ℂ, ε≠0 ∧ ε∉bad ∧
          ∀ (ι : Type) (b : Basis ι ℂ (Source n ((h-1)+1) k)),
          ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
            finrank ℂ (range (family low n ((h-1)+1) k w e t +
              θ • direction low t e p E M D ε b)) =
            min (finrank ℂ (Domain low n ((h-1)+1) k w e t))
                (finrank ℂ (Target low n ((h-1)+1) k w e t)) := by
  obtain ⟨p,E,M,D,hi,hu,hm,hker,hE,hall⟩ := both_orientations h k n w e he hk hw hk' hn'
  refine ⟨p,E,M,D,hi,hu,hm,hker,hE,?_⟩
  intro low t ht bad hb
  obtain ⟨ε,hε,ha,hr⟩ := hall low t ht bad hb
  refine ⟨ε,hε,ha,?_⟩
  intro ι b
  apply full_pencil _ (arrayMap low t p E M D ε) _ _ bad hb
  · exact fun x => DFunLike.congr_fun (compressed low t ht p E hE M D ε b) x
  · have hp : h-1+1=h := by omega
    rw [hr,hp]
#print axioms column
#print axioms compressed
#print axioms unbalanced
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- Terminal.lean -/
/-! §5. A single endomorphism implements all prescribed terminal
columns, regardless of the unequal lengths of the paths. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I] {s : I → ℕ}
abbrev Positions (s : I → ℕ) := (i : I) → Fin (s i+1) → ℂ

def along (s : I → ℕ) (i : I) (k : ℕ) : Positions s :=
  fun j v => if i=j ∧ k=v.val then 1 else 0

def terminalShift (v : I → Positions s) : Module.End ℂ (Positions s) where
  toFun x j u :=
    (if u.val=0 then 0 else x j ⟨u.val-1,by omega⟩) +
      ∑ i, x i (Fin.last (s i)) * v i j u
  map_add' x y := by
    funext j u
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    split <;> ring
  map_smul' a x := by
    funext j u
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sum, mul_assoc]
    split <;> ring

theorem step_along (v : I → Positions s) (i : I) (k : ℕ) (hk : k < s i) :
    terminalShift v (along s i k)=along s i (k+1) := by
  funext j u
  have h (a : I) : along s i k a (Fin.last (s a))=0 := by
    unfold along
    exact if_neg (by rintro ⟨rfl,h⟩;simp at h;omega)
  simp only [terminalShift,coe_mk,AddHom.coe_mk,h,zero_mul,sum_const_zero,add_zero]
  unfold along
  split_ifs <;> first | rfl | (exfalso; grind)

theorem terminal_along (v : I → Positions s) (i : I) :
    terminalShift v (along s i (s i))=v i := by
  funext j u
  have h (a : I) : along s i (s i) a (Fin.last (s a))=if i=a then 1 else 0 := by
    by_cases ha : i=a
    · subst a;simp [along]
    simp [along,ha]
  have h' : along s i (s i) j ⟨u.val-1,by omega⟩=0 ∨ u.val=0 := by
    by_cases hu : u.val=0
    · exact Or.inr hu
    left
    unfold along
    exact if_neg (by rintro ⟨rfl,hj⟩;simp at hj;omega)
  simp only [terminalShift,coe_mk,AddHom.coe_mk,h,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rcases h' with h'|h' <;> simp [h']

theorem prescribe (v : I → Positions s) (i : I) :
    (terminalShift v ^ (s i+1)) (along s i 0) = v i := by
  have hp (k : ℕ) (hk : k≤ s i) :
      (terminalShift v ^ k) (along s i 0)=along s i k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,ih (by omega),step_along v i k (by omega)]
  rw [pow_succ',Module.End.mul_apply,hp _ le_rfl,terminal_along]

theorem donor_terminal (v : I → Positions s) (t : ℕ) (i : I) (hs : s i=t+1) :
    (terminalShift v ^ (t+2)) (along s i 0)=v i := by
  rw [show t+2=s i+1 by omega,prescribe]
#print axioms step_along
#print axioms donor_terminal
end
end ResearchVerification.Friedland.RectH2.Chain

end
