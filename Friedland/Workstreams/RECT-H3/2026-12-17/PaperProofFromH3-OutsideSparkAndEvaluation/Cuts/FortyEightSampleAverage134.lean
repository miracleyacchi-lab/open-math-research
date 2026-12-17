import FortyEightWideRank134
import FortyEightCorrelatedEval134
import FortyEightCutTstar133

/-! Combine exact finite sampling with the actual evaluation bound.
Evaluation is at the same labelled coordinates after deleting exactly
the owned support. No rank inequality is assumed as an input. -/
namespace RectangularH3.FortyEight
open Module Submodule Set
open scoped BigOperators
noncomputable section

def retainedSupport134 {I : Type*} {n b : ℕ} (support : Finset I) (owner : I → Fin b)
    (e : OrderedOwners133 n b) : Finset I := by
  classical
  exact support.filter (fun i => owner i ∉ Set.range e)

theorem retained_card134 {I : Type*} {n b : ℕ} (support : Finset I) (owner : I → Fin b)
    (e : OrderedOwners133 n b) :
    (retainedSupport134 support owner e).card + omittedSupported133 support owner e = support.card := by
  classical
  unfold retainedSupport134 omittedSupported133
  rw [Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (s := support) _

variable {E K F A I : Type*} [Field E] [Infinite E] [CommRing K] [Algebra K E]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype A] {b n q₀ a₀ : ℕ}

private theorem cast_eval_bound134 (R D S O H C Q : ℕ)
    (hS : H+O = S) (hC : C ≤ Q)
    (he : min R (H-C) ≤ D) :
    min (R : F) ((S : F)-O-Q) ≤ (D : F) := by
  have hcut : (H : F)-(C : F) ≤ ((H-C : ℕ) : F) := by
    by_cases h : C ≤ H
    · rw [Nat.cast_sub h]
    · have hn : H-C=0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [hn,Nat.cast_zero]
      exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))
  have hm : ((S : F)-(O : F)-(Q : F)) ≤ ((H-C : ℕ) : F) := by
    have hs : (H : F)+O=S := by exact_mod_cast hS
    have hq : (C : F) ≤ Q := by exact_mod_cast hC
    apply le_trans ?_ hcut
    linarith
  exact (min_le_min le_rfl hm).trans (by exact_mod_cast he)

theorem actual_sample_tstar134
    (hb : 0<b) (hnb : n+1≤b)
    (support : Finset I) (owner : I → Fin b)
    (q : Fin b → ℕ) (p : ∀ j, Fin (q j) → A → K)
    (C : Fin b → Submodule E (Dual E (A → E)))
    (hlin : ∀ j, LinearIndependent E (evalParentForms134 (E:=E) p j))
    (hC : ∀ j, C j ≤ span E (range (evalParentForms134 (E:=E) p j)))
    (Q : ℕ) (hQ : ∀ j, q j ≤ Q)
    (s : ∀ (e : OrderedOwners133 (n+1) b) t, Fin q₀ ↪ Fin (q (e t)))
    (hJoint : ∀ e, JointPrefix133 a₀ (fun t i => evalParentForms134 (E:=E) p (e t) (s e t i)))
    (hq : 0<q₀) (ha : 0<a₀) (hqa : q₀≤a₀)
    (z : I → A → E)
    (hz : ∀ e : OrderedOwners133 (n+1) b,
      AlgebraicIndependent K (fun a : (retainedSupport134 support owner e) × A => z a.1.val a.2))
    {N v rho : F} (hN : 0<N) (hSN : (support.card : F)≤N)
    (hSupp : N*(v/rho) ≤ (support.card : F))
    (hT : 0 < sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : F)
      ((lowChoices132 n q₀ a₀).card : F) (∑ j, ((q j-finrank E (C j) : ℕ) : F)) N) :
    sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : F)
      ((lowChoices132 n q₀ a₀).card : F) (∑ j, ((q j-finrank E (C j) : ℕ) : F)) N * (v/rho) -
      (((n+1 : ℕ):F)/b)*(Q : F)*(∑ j, ((q j-finrank E (C j) : ℕ) : F)) ≤
        ownerSampleMean133 (fun e : OrderedOwners133 (n+1) b =>
          (finrank E ((productSpace (fun t => C (e t))).map
            (evaluationOn27 (fun a : retainedSupport134 support owner e => z a.val))) : F)) := by
  let h (j : Fin b) : ℕ := q j - finrank E (C j)
  let R (e : OrderedOwners133 (n+1) b) : ℕ := finrank E (productSpace (fun t => C (e t)))
  let D (e : OrderedOwners133 (n+1) b) : ℕ :=
    finrank E ((productSpace (fun t => C (e t))).map
      (evaluationOn27 (fun a : retainedSupport134 support owner e => z a.val)))
  have hCut (e : OrderedOwners133 (n+1) b) :
      (lowChoices132 (n+1) q₀ a₀).card ≤ R e + (lowChoices132 n q₀ a₀).card * ∑ t, h (e t) :=
    actual_wide_cut_rank134 (fun t => evalParentForms134 (E:=E) p (e t))
      (fun t => hlin (e t)) (s e) (hJoint e) hqa (fun t => C (e t)) (fun t => hC (e t))
  have hEval (e : OrderedOwners133 (n+1) b) :
      min (R e : F) ((support.card : F)-(omittedSupported133 support owner e : F)-
        (Q : F)*cutsAt133 (fun j => (h j : F)) e) ≤ (D e : F) := by
    have hh := actual_cut_evaluation134 (fun t => q (e t)) (fun t => p (e t))
      (fun t => hlin (e t)) (fun t => C (e t)) (fun t => hC (e t))
      (fun a : retainedSupport134 support owner e => z a.val) (hz e)
    have hc : ∑ t : Fin (n+1), h (e t)*finrank E (C (e t)) ≤ Q*∑ t, h (e t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      have hl := Submodule.finrank_mono (hC (e t))
      rw [finrank_span_eq_card (hlin (e t)),Fintype.card_fin] at hl
      exact (Nat.mul_le_mul_left _ (hl.trans (hQ (e t)))).trans_eq (Nat.mul_comm _ _)
    have hn : min (R e)
        ((retainedSupport134 support owner e).card-∑ t, h (e t)*finrank E (C (e t))) ≤ D e := by
      simpa only [Fintype.card_coe] using hh
    have he := cast_eval_bound134 (F:=F) _ _ _ _ _ _ _
      (retained_card134 support owner e) hc hn
    simpa only [cutsAt133,Nat.cast_mul,Nat.cast_sum] using he
  have hcn (e : OrderedOwners133 (n+1) b) :
      ((lowChoices132 (n+1) q₀ a₀).card : F) ≤
        R e + ((lowChoices132 n q₀ a₀).card : F)*cutsAt133 (fun j => (h j : F)) e := by
    rw [cutsAt133,←Nat.cast_sum]
    exact_mod_cast hCut e
  exact supported_tstar_mean133 hb hnb support owner (fun j => (h j : F))
    (Nat.cast_pos.mpr (low_choices_pos133 ha hq)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) hN hSN hSupp hT (fun e => (R e : F))
    (fun e => (D e : F)) (fun _ => Nat.cast_nonneg _) hcn hEval

#print axioms actual_sample_tstar134
end
end RectangularH3.FortyEight
