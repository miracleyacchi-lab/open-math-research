import CoreFanJointPartialBlocks320
import CoreFanRecordAligned304

/-! Only the regular chart has to equal the literal readout. An open
denominator guard makes the ordinary literal partials the actual formal
Jacobian columns, so the block argument can be applied at the seed. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact Filter
open scoped Topology
noncomputable section

theorem fan_readout_partial_transfer323 {σ τ : Type*} [DecidableEq σ]
    (d : MvPolynomial σ ℂ) (N : τ → MvPolynomial σ ℂ)
    (rec : (σ → ℂ) → τ → ℂ) (x : σ → ℂ) (hd : eval x d ≠ 0)
    (he : ∀ y, eval y d ≠ 0 → ∀ i, rec y i = eval y (N i) / eval y d)
    (i : τ) (j : σ) (q : ℂ)
    (h : HasDerivAt (fun t => rec (Function.update x j t) i) q (x j)) :
    HasDerivAt (fun t => eval (Function.update x j t) (N i) /
      eval (Function.update x j t) d) q (x j) := by
  have hc := (fanRecordPolyPartial286 x j d).continuousAt
  have h0 : eval (Function.update x j (x j)) d ≠ 0 := by
    rwa [Function.update_eq_self]
  exact h.congr_of_eventuallyEq ((hc.eventually_ne h0).mono (fun _ hz => (he _ hz i).symm))

theorem fan_literal_joint_seed323 {σ ν γ δ : Type*}
    [Fintype σ] [Fintype ν] [Fintype γ] [Fintype δ] [DecidableEq σ] [DecidableEq ν]
    (D : MvPolynomial (σ ⊕ ν) ℂ)
    (N : (γ ⊕ δ) → MvPolynomial (σ ⊕ ν) ℂ)
    (rec : (σ ⊕ ν → ℂ) → (γ ⊕ δ → ℂ))
    (x : σ ⊕ ν → ℂ) (hD : eval x D ≠ 0)
    (he : ∀ z, eval z D ≠ 0 → ∀ i, rec z i = eval z (N i) / eval z D)
    (G : Matrix γ σ ℂ) (V : Matrix δ ν ℂ)
    (hG : Function.Surjective G.mulVec) (hV : Function.Surjective V.mulVec)
    (hCore : ∀ i j, HasDerivAt (fun t => rec (Function.update x (.inl j) t) (.inl i))
      (G i j) (x (.inl j)))
    (hFixed : ∀ (i : γ) (j : ν) (t : ℂ),
      rec (Function.update x (.inr j) t) (.inl i) = rec x (.inl i))
    (hReserve : ∀ i j, HasDerivAt (fun t => rec (Function.update x (.inr j) t) (.inr i))
      (V i j) (x (.inr j))) :
    Function.Surjective (fanRecordJac286 D N x).mulVec := by
  apply fan_joint_formal_seed320 D N x hD G V hG hV
  · intro i j
    exact fan_readout_partial_transfer323 D N rec x hD he _ _ _ (hCore i j)
  · intro i j
    apply fan_readout_partial_transfer323 D N rec x hD he
    simpa only [hFixed] using hasDerivAt_const (x (.inr j)) (rec x (.inl i))
  · intro i j
    exact fan_readout_partial_transfer323 D N rec x hD he _ _ _ (hReserve i j)

#print axioms fan_readout_partial_transfer323
#print axioms fan_literal_joint_seed323
end
end RectangularH3.FortyEight.SmallWide
