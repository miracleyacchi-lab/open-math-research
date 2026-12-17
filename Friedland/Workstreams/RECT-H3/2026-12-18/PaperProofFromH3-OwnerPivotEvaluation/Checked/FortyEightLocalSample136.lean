import FortyEightSampleAverage134
import FortyEightOwnerCut136

/-! The owner coefficient field is local to each distinct tuple. -/
namespace RectangularH3.FortyEight
open Module Submodule Set
open scoped BigOperators
noncomputable section

variable {F A I L : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype A] {b n q₀ a₀ : ℕ}

private theorem cast_eval_bound135 (R D S O H C Q : ℕ)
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

theorem local_owner_sample_tstar136
    (hb : 0<b) (hnb : n+1≤b)
    (support : Finset I) (owner : L → Fin b) (x : I ↪ L)
    (m : Fin b → ℕ) (roster : ∀ j, Fin (m j) → L)
    (hRoster : ∀ j i, owner (roster j i) = j)
    (z : L × A → ℂ) (hz : AlgebraicIndependent ℚ z)
    (hli : ∀ j, LinearIndependent ℂ (fun i a => z (roster j i,a)))
    (C : Fin b → Submodule ℂ (Dual ℂ (A → ℂ)))
    (hC : ∀ j, C j ≤ (Submodule.span ℂ
      (range fun (i : Fin (m j)) (a : A) => z (roster j i,a))).dualAnnihilator)
    (Q : ℕ) (hQ : ∀ j, Fintype.card A - m j ≤ Q)
    (hProduct : ∀ e : OrderedOwners133 (n+1) b,
      (lowChoices132 (n+1) q₀ a₀).card ≤ finrank ℂ (productSpace (fun t => C (e t))) +
        (lowChoices132 n q₀ a₀).card * ∑ t, (Fintype.card A - m (e t) - finrank ℂ (C (e t))))
    (hq : 0<q₀) (ha : 0<a₀)
    {N v rho : F} (hN : 0<N) (hSN : (support.card : F)≤N)
    (hSupp : N*(v/rho) ≤ (support.card : F))
    (hT : 0 < sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : F)
      ((lowChoices132 n q₀ a₀).card : F) (∑ j, ((Fintype.card A - m j - finrank ℂ (C j) : ℕ) : F)) N) :
    sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : F)
      ((lowChoices132 n q₀ a₀).card : F) (∑ j, ((Fintype.card A - m j - finrank ℂ (C j) : ℕ) : F)) N * (v/rho) -
      (((n+1 : ℕ):F)/b)*(Q : F)*(∑ j, ((Fintype.card A - m j - finrank ℂ (C j) : ℕ) : F)) ≤
        ownerSampleMean133 (fun e : OrderedOwners133 (n+1) b =>
          (finrank ℂ ((productSpace (fun t => C (e t))).map
            (evaluationOn27 (fun a : retainedSupport134 support (owner ∘ x) e => fun i => z (x a.val,i)))) : F)) := by
  classical
  let h (j : Fin b) : ℕ := Fintype.card A - m j - finrank ℂ (C j)
  let R (e : OrderedOwners133 (n+1) b) : ℕ := finrank ℂ (productSpace (fun t => C (e t)))
  let D (e : OrderedOwners133 (n+1) b) : ℕ :=
    finrank ℂ ((productSpace (fun t => C (e t))).map
      (evaluationOn27 (fun a : retainedSupport134 support (owner ∘ x) e => fun i => z (x a.val,i))))
  have hEval (e : OrderedOwners133 (n+1) b) :
      min (R e : F) ((support.card : F)-(omittedSupported133 support (owner ∘ x) e : F)-
        (Q : F)*cutsAt133 (fun j => (h j : F)) e) ≤ (D e : F) := by
    let w : (retainedSupport134 support (owner ∘ x) e) ↪ L :=
      (Function.Embedding.subtype _).trans x
    have hw (i : retainedSupport134 support (owner ∘ x) e) (t : Fin (n+1))
        (j : Fin (m (e t))) : w i ≠ roster (e t) j := by
      intro h
      have hi := (Finset.mem_filter.mp i.property).2
      apply hi
      exact ⟨t,(hRoster (e t) j).symm.trans (congrArg owner h).symm⟩
    have hh := actual_owner_cut136 z hz (fun t => m (e t)) (fun t => roster (e t)) w hw
      (fun t => hli (e t)) (fun t => C (e t)) (fun t => hC (e t))
    have hc : ∑ t : Fin (n+1), h (e t)*finrank ℂ (C (e t)) ≤ Q*∑ t, h (e t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      have hl := Submodule.finrank_mono (hC (e t))
      have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq
        (Submodule.span ℂ (range fun (i : Fin (m (e t))) (a : A) => z (roster (e t) i,a)))
      rw [finrank_span_eq_card (hli (e t)), Fintype.card_fin,
        Module.finrank_fintype_fun_eq_card] at hd
      exact (Nat.mul_le_mul_left _ (show finrank ℂ (C (e t)) ≤ Q from by
        have hqt := hQ (e t)
        omega)).trans_eq (Nat.mul_comm _ _)
    have hn : min (R e)
        ((retainedSupport134 support (owner ∘ x) e).card-∑ t, h (e t)*finrank ℂ (C (e t))) ≤ D e := by
      have hwe : (fun (i : retainedSupport134 support (owner ∘ x) e) a => z (w i,a)) =
          (fun i a => z (x i.val,a)) := by
        funext i a
        rfl
      rw [hwe] at hh
      simpa only [Fintype.card_coe, R, D, h] using hh
    have he := cast_eval_bound135 (F:=F) _ _ _ _ _ _ _
      (retained_card134 support (owner ∘ x) e) hc hn
    simpa only [cutsAt133,Nat.cast_mul,Nat.cast_sum] using he
  have hcn (e : OrderedOwners133 (n+1) b) :
      ((lowChoices132 (n+1) q₀ a₀).card : F) ≤
        R e + ((lowChoices132 n q₀ a₀).card : F)*cutsAt133 (fun j => (h j : F)) e := by
    rw [cutsAt133,←Nat.cast_sum]
    exact_mod_cast hProduct e
  exact supported_tstar_mean133 hb hnb support (owner ∘ x) (fun j => (h j : F))
    (Nat.cast_pos.mpr (low_choices_pos133 ha hq)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) hN hSN hSupp hT (fun e => (R e : F))
    (fun e => (D e : F)) (fun _ => Nat.cast_nonneg _) hcn hEval

#print axioms local_owner_sample_tstar136
end
end RectangularH3.FortyEight
