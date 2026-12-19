import CoreFanFoldedHigh277
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Derivative of the retained-cell incidence in the high-contact case.
Both flag graph coordinates contribute to the derivative of each
annihilator. The record velocity is never used as a substitute for the
motion of the flag, and each shared cell retains just its chosen owner. -/
namespace RectangularH3.FortyEight.SmallWide
open Filter LinearMap
open scoped BigOperators Topology
noncomputable section
variable {I Q : Type} [Fintype Q] {k w g E : ℕ}

def fanHighCovector354 (z : Fin (w+g) → Q → ℂ) (v : Fin (E-(w+g)) → Q → ℂ)
    (b : Fin k → Fin g → Fin (w+g) → ℂ)
    (e : Fin k → Fin w → Fin (w+g) → ℂ)
    (u : FanFlagCoords277 ℂ k w g E) (i : Fin k) (j : Fin g) (q : Q) : ℂ :=
  ∑ a, (b i j a + ∑ d, u.2 i d j * e i d a) *
       (z a q + ∑ l, u.1 l a * v l q)

def fanHighCovectorJet354 (z : Fin (w+g) → Q → ℂ) (v : Fin (E-(w+g)) → Q → ℂ)
    (b : Fin k → Fin g → Fin (w+g) → ℂ)
    (e : Fin k → Fin w → Fin (w+g) → ℂ)
    (u : FanFlagCoords277 ℂ k w g E) (i : Fin k) (j : Fin g) (q : Q) : ℂ :=
  ∑ a, ((∑ d, u.2 i d j * e i d a) * z a q +
         b i j a * ∑ l, u.1 l a * v l q)

omit [Fintype Q] in
theorem fan_high_covector_deriv354
    (z : Fin (w+g) → Q → ℂ) (v : Fin (E-(w+g)) → Q → ℂ)
    (b : Fin k → Fin g → Fin (w+g) → ℂ) (e : Fin k → Fin w → Fin (w+g) → ℂ)
    (u : ℂ → FanFlagCoords277 ℂ k w g E) (d : FanFlagCoords277 ℂ k w g E)
    (hu : u 0 = 0)
    (h₁ : ∀ l a, HasDerivAt (fun t => (u t).1 l a) (d.1 l a) 0)
    (h₂ : ∀ i l j, HasDerivAt (fun t => (u t).2 i l j) (d.2 i l j) 0)
    (i : Fin k) (j : Fin g) (q : Q) :
    HasDerivAt (fun t => fanHighCovector354 z v b e (u t) i j q)
      (fanHighCovectorJet354 z v b e d i j q) 0 := by
  unfold fanHighCovector354 fanHighCovectorJet354
  apply HasDerivAt.fun_sum
  intro a _
  have hleft := (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun l _ => (h₂ i l j).mul_const (e i l a))).const_add (b i j a)
  have hright := (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun l _ => (h₁ l a).mul_const (v l q))).const_add (z a q)
  simpa [hu] using hleft.fun_mul hright

theorem fan_covector_pair_derivative354
    (a b : ℂ → Q → ℂ) (a' b' : Q → ℂ)
    (ha : ∀ q, HasDerivAt (fun t => a t q) (a' q) 0)
    (hb : ∀ q, HasDerivAt (fun t => b t q) (b' q) 0)
    (hzero : ∀ᶠ t in 𝓝 (0:ℂ), ∑ q, a t q * b t q = 0) :
    (∑ q, (a' q * b 0 q + a 0 q * b' q)) = 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun q _ => (ha q).fun_mul (hb q))
  exact h.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hzero)

def fanHighTest354 (z : Fin (w+g) → Q → ℂ) (b : Fin k → Fin g → Fin (w+g) → ℂ) :
    Fin k → (Q → ℂ) →ₗ[ℂ] (Fin g → ℂ) := fun i =>
  { toFun := fun v j => ∑ q, v q * (∑ a, b i j a * z a q)
    map_add' := by intro f h; funext j; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c f; funext j; simp [mul_assoc,Finset.mul_sum,smul_eq_mul] }

def fanHighMotion354 (owner : I → Fin k) (p : I → Q → ℂ)
    (z : Fin (w+g) → Q → ℂ) (v : Fin (E-(w+g)) → Q → ℂ)
    (b : Fin k → Fin g → Fin (w+g) → ℂ) (e : Fin k → Fin w → Fin (w+g) → ℂ) :
    FanFlagCoords277 ℂ k w g E →ₗ[ℂ] (I → Fin g → ℂ) where
  toFun D i j := ∑ q, p i q * fanHighCovectorJet354 z v b e D (owner i) j q
  map_add' := by
    intro U V
    funext i j
    have h (q : Q) :
        fanHighCovectorJet354 z v b e (U + V) (owner i) j q =
          fanHighCovectorJet354 z v b e U (owner i) j q +
          fanHighCovectorJet354 z v b e V (owner i) j q := by
      simp only [fanHighCovectorJet354,Prod.fst_add,Prod.snd_add,Pi.add_apply,
        add_mul,mul_add,Finset.sum_add_distrib]
      abel
    simp only [h,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c U
    funext i j
    have h (q : Q) :
        fanHighCovectorJet354 z v b e (c • U) (owner i) j q =
          c * fanHighCovectorJet354 z v b e U (owner i) j q := by
      have hA (a : Fin (w+g)) :
          (∑ d, (c • U).2 (owner i) d j * e (owner i) d a) =
            c * ∑ d, U.2 (owner i) d j * e (owner i) d a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        change (c * U.2 (owner i) d j) * _ = _
        ring
      have hB (a : Fin (w+g)) :
          (∑ l, (c • U).1 l a * v l q) = c * ∑ l, U.1 l a * v l q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        change (c * U.1 l a) * _ = _
        ring
      simp only [fanHighCovectorJet354,hA,hB]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    change (∑ q, p i q * fanHighCovectorJet354 z v b e (c • U) (owner i) j q) =
      c * (∑ q, p i q * fanHighCovectorJet354 z v b e U (owner i) j q)
    simp only [h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring

theorem fan_high_incidence_derivative354
    (owner : I → Fin k) (p : ℂ → I → Q → ℂ) (dp : I → Q → ℂ)
    (z : Fin (w+g) → Q → ℂ) (v : Fin (E-(w+g)) → Q → ℂ)
    (b : Fin k → Fin g → Fin (w+g) → ℂ) (e : Fin k → Fin w → Fin (w+g) → ℂ)
    (u : ℂ → FanFlagCoords277 ℂ k w g E) (d : FanFlagCoords277 ℂ k w g E)
    (hu : u 0 = 0)
    (hp : ∀ i q, HasDerivAt (fun t => p t i q) (dp i q) 0)
    (h₁ : ∀ l a, HasDerivAt (fun t => (u t).1 l a) (d.1 l a) 0)
    (h₂ : ∀ i l j, HasDerivAt (fun t => (u t).2 i l j) (d.2 i l j) 0)
    (hzero : ∀ i j, ∀ᶠ t in 𝓝 (0:ℂ), ∑ q, p t i q *
      fanHighCovector354 z v b e (u t) (owner i) j q = 0) :
    coreCellLinearize275 owner (fanHighTest354 z b) (fanHighMotion354 owner (p 0) z v b e)
      (dp,d) = 0 := by
  funext i j
  have h := fan_covector_pair_derivative354 (fun t => p t i)
    (fun t => fanHighCovector354 z v b e (u t) (owner i) j) (dp i)
    (fanHighCovectorJet354 z v b e d (owner i) j)
    (hp i) (fun q => fan_high_covector_deriv354 z v b e u d hu h₁ h₂ (owner i) j q) (hzero i j)
  change (∑ q, dp i q * (∑ a, b (owner i) j a * z a q)) +
    (∑ q, p 0 i q * fanHighCovectorJet354 z v b e d (owner i) j q) = 0
  simpa only [fanHighCovector354,hu,Prod.snd_zero,Prod.fst_zero,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,add_zero,Finset.sum_add_distrib] using h

#print axioms fan_high_incidence_derivative354
end
end RectangularH3.FortyEight.SmallWide
