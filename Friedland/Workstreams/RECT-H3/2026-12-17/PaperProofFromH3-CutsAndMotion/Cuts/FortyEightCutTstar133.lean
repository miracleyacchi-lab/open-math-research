import FortyEightCutRank132
import FortyEightTstar133

/-! Attach the genuine correlated-cut echelon rank estimate directly
to the averaged fixed-support inequality in FORTYEIGHT §3. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
noncomputable section

variable {F V K : Type*} [Field F] [CommRing V] [Algebra F V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A b n q : ℕ}

/-- The zero low-index tuple certifies that B_n is positive under
the paper's strict positive list-width and threshold assumptions. -/
theorem low_choices_pos133 (hA : 0 < A) (hq : 0 < q) :
    0 < (lowChoices132 n q A).card := by
  let z : Fin q := ⟨0,hq⟩
  apply Finset.card_pos.mpr
  refine ⟨fun _ => z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  simpa [z] using hA

theorem fortyEight_cut_tstar133 {I : Type*}
    (hb : 0 < b) (hnb : n+1 ≤ b)
    (support : Finset I) (owner : I → Fin b) (hCut : Fin b → ℕ)
    (parent : OrderedOwners133 (n+1) b → Fin (n+1) → Fin q → V)
    (lost : OrderedOwners133 (n+1) b → Fin (n+1) → Finset (Fin q))
    (coef : OrderedOwners133 (n+1) b → Fin (n+1) → Fin q → Fin q → F)
    (htri : ∀ e i j k, j < k → coef e i j k = 0)
    (hdiag : ∀ e i j, j ∉ lost e i → coef e i j j ≠ 0)
    (hP : ∀ e, LinearIndependent F (fun j : LowIdx132 (n+1) q A => oldProduct132 (parent e) j.val))
    (U : OrderedOwners133 (n+1) b → Submodule F V)
    (hfinite : ∀ e, Module.Finite F (U e))
    (hmem : ∀ e (j : KeptIdx132 A (lost e)), cutProduct132 (parent e) (coef e) j.val ∈ U e)
    (hLost : ∀ e i, (lost e i).card ≤ hCut (e i))
    {Q N v rho : K} (hQ : 0 ≤ Q)
    (hB : 0 < (lowChoices132 (n+1) q A).card)
    (hN : 0 < N) (hSN : (support.card : K) ≤ N) (hSupport : N*(v/rho) ≤ support.card)
    (hT : 0 < sampleTstar133 (n+1) b
      ((lowChoices132 (n+1) q A).card : K) ((lowChoices132 n q A).card : K) (∑ j, (hCut j : K)) N)
    (evalRank : OrderedOwners133 (n+1) b → ℕ)
    (hEval : ∀ e, min ((Module.finrank F (U e)) : K)
      ((support.card : K)-(omittedSupported133 support owner e : K)-
          Q*cutsAt133 (fun j => (hCut j : K)) e) ≤ (evalRank e : K)) :
    sampleTstar133 (n+1) b
      ((lowChoices132 (n+1) q A).card : K) ((lowChoices132 n q A).card : K) (∑ j, (hCut j : K)) N * (v/rho) -
      (((n+1 : ℕ) : K)/b)*Q*(∑ j, (hCut j : K)) ≤
        ownerSampleMean133 (fun e => (evalRank e : K)) := by
  let R : OrderedOwners133 (n+1) b → K := fun e => Module.finrank F (U e)
  have hc (e : OrderedOwners133 (n+1) b) :
      (lowChoices132 (n+1) q A).card ≤
        Module.finrank F (U e) + (lowChoices132 n q A).card * ∑ i, hCut (e i) := by
    let := hfinite e
    refine (cut_product_rank_loss132 (parent e) (lost e) (coef e) (htri e) (hdiag e)
      (hP e) (U e) (hmem e)).trans ?_
    apply Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
    exact Finset.sum_le_sum (fun i _ => hLost e i)
  have hc' (e : OrderedOwners133 (n+1) b) :
      ((lowChoices132 (n+1) q A).card : K) ≤
        R e + ((lowChoices132 n q A).card : K) * cutsAt133 (fun j => (hCut j : K)) e := by
    rw [cutsAt133,←Nat.cast_sum]
    dsimp only [R]
    exact_mod_cast hc e
  exact supported_tstar_mean133 hb hnb support owner (fun j => (hCut j : K))
    (Nat.cast_pos.mpr hB) (Nat.cast_nonneg _) hQ (fun _ => Nat.cast_nonneg _)
    hN hSN hSupport hT R _ (fun _ => Nat.cast_nonneg _) hc' hEval

#print axioms low_choices_pos133
#print axioms fortyEight_cut_tstar133
end
end RectangularH3.FortyEight
