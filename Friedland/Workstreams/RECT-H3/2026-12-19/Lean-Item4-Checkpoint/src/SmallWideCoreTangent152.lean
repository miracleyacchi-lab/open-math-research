import SmallWideCoreNormalization152

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

def coreVelocity152 (D : Blocks149 n q R p)
    (u : Label149 R → Fin p → ℂ) (v : Label149 R → Col149 n → ℂ)
    (Q : Fin p → Col149 n → Out149 q → ℂ) : Prop :=
  ∀ l d, (∑ i, ∑ j, literalRadial149 D l i j * Q i j d) =
    -((∑ i, u l i * (∑ j, D.globalY l j * D.globalF i j d)) +
      (∑ j, v l j * (∑ i, D.x l i * D.globalF i j d)))

def coreTrace152 (T Q : Fin p → Col149 n → Out149 q → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ d, T i j d * Q i j d

theorem core_trace_variation152 (D : Blocks149 n q R p)
    (β : Label149 R → Out149 q → ℂ)
    (u : Label149 R → Fin p → ℂ) (v : Label149 R → Col149 n → ℂ)
    (Q : Fin p → Col149 n → Out149 q → ℂ) (hQ : coreVelocity152 D u v Q) :
    coreTrace152 (rowSum149 D β) Q = -LiteralVariations149 D β u v := by
  have hre :
      (∑ i, ∑ j, ∑ d, (∑ l, literalRadial149 D l i j * β l d) * Q i j d)
      = ∑ l, ∑ d, β l d * (∑ i, ∑ j, literalRadial149 D l i j * Q i j d) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, i, 2, j]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change _ = _
  rw [show coreTrace152 (rowSum149 D β) Q =
      ∑ i, ∑ j, ∑ d, (∑ l, literalRadial149 D l i j * β l d) * Q i j d from rfl]
  rw [hre]
  unfold coreVelocity152 at hQ
  simp_rw [hQ, mul_neg, Finset.sum_neg_distrib]
  rfl

/-- Ordered injectivity kills every Grassmann cotangent annihilator.
The two analytic inputs are the actual exact quotient and integrable
first-order lifts of arbitrary independent factor variations. -/
theorem core_no_cotangent152 (D : Blocks149 n q R p)
    (T : Fin p → Col149 n → Out149 q → ℂ)
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hOff : ∀ i : Fin p, k ≤ i.val → ∀ u d, T i u d = 0)
    (hSelf : ∀ i : Fin p, i.val < k → ∀ u j, ∑ d, T i u d * D.globalF i j d = 0)
    (hLift : ∀ u v, ∃ Q, coreVelocity152 D u v Q)
    (hAnn : ∀ u v Q, coreVelocity152 D u v Q → coreTrace152 T Q = 0)
    (hOrd : ∀ g h (B : Fin (R g) → Fin (q h) → ℂ), OrderedCotangent149 D k g h B → B = 0) :
    T = 0 := by
  classical
  have hGauge (A : Out149 q → Out149 q → ℂ) := hAnn 0 0 (fun i j d => ∑ e, D.globalF i j e * A e d) (by
    intro l d
    have hz : coreQuotient152 D (literalRadial149 D l) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hKer]
      exact Submodule.subset_span (Set.mem_range_self l)
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, neg_zero]
    rw [show (∑ i, ∑ j, literalRadial149 D l i j * (∑ e, D.globalF i j e * A e d))
       = ∑ e, coreQuotient152 D (literalRadial149 D l) e * A e d by
      simp only [coreQuotient152, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      conv_lhs =>
        enter [2,i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]]
    simp [hz])
  obtain ⟨β, hT, h0, h1⟩ := core_normalize152 (k := k) D T hKer hGauge hOff hSelf
  have hTe : T = rowSum149 D β := funext fun i => funext fun u => funext fun d => hT i u d
  have hvar u v : LiteralVariations149 D β u v = 0 := by
    obtain ⟨Q,hQ⟩ := hLift u v
    have hh := hAnn u v Q hQ
    rw [hTe, core_trace_variation152 D β u v Q hQ,neg_eq_zero] at hh
    exact hh
  have hβ : β = 0 := by
    funext l d
    obtain ⟨g,l⟩ := l
    obtain ⟨h,d⟩ := d
    exact congrFun (congrFun (hOrd g h _ (unrestricted_variations_give_ordered149 D β h0 h1 hvar g h)) l) d
  rw [hTe,hβ]
  funext i u d
  simp [rowSum149]

#print axioms core_no_cotangent152
end
end RectangularH3.FortyEight.SmallWide
