import FortyEightLocalSample136
import FortyEightEvalToCode134

/-! Send the same per-tuple evaluation bound to the actual column codes. -/
namespace RectangularH3.FortyEight
open Module Submodule Set
open scoped BigOperators Pointwise
noncomputable section

variable {F A I L : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype A] [Fintype I] {b n q₀ a₀ : ℕ}

theorem owner_sample_to_code136
    (hb : 0<b) (hnb : n+1≤b)
    (support : Finset I) (owner : L → Fin b) (x : I ↪ L)
    (m : Fin b → ℕ) (roster : ∀ j, Fin (m j) → L)
    (hRoster : ∀ j i, owner (roster j i) = j)
    (z : L × A → ℂ) (hz : AlgebraicIndependent ℚ z)
    (hli : ∀ j, LinearIndependent ℂ (fun i a => z (roster j i,a)))
    (C : Fin b → Submodule ℂ (Dual ℂ (A → ℂ)))
    (hC : ∀ j, C j ≤ (Submodule.span ℂ
      (range fun (i : Fin (m j)) (a : A) => z (roster j i,a))).dualAnnihilator)
    (W : Submodule ℂ (I → ℂ)) (w : I → ℂ) (hw : w ∈ W)
    (hSupport : ∀ i ∈ support, w i ≠ 0)
    (D : Fin b → Submodule ℂ (I → ℂ))
    (hD : ∀ j (g : C j), (fun i => g.val (fun a => z (x i,a))) ∈ D j)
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
          (finrank ℂ ((∏ t, D (e t)) * W) : F)) := by
  classical
  refine (local_owner_sample_tstar136 hb hnb support owner x m roster hRoster z hz hli C hC
    Q hQ hProduct hq ha hN hSN hSupp hT).trans ?_
  unfold ownerSampleMean133
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro e _
  let s : (retainedSupport134 support (owner ∘ x) e) ↪ I := Function.Embedding.subtype _
  have hs (j : retainedSupport134 support (owner ∘ x) e) : w (s j) ≠ 0 :=
    hSupport j.val (Finset.mem_filter.mp j.property).1
  have hcol (t : Fin (n+1)) (g : C (e t)) :
      ∃ u ∈ D (e t), ∀ j, u (s j) = g.val (fun a => z (x (s j),a)) :=
    ⟨_, hD (e t) g, fun _ => rfl⟩
  have hr := surviving_product_rank134 (fun t => C (e t)) (fun t => D (e t)) W w hw s
    (fun i a => z (x i,a)) hs hcol
  exact_mod_cast hr

#print axioms owner_sample_to_code136
end
end RectangularH3.FortyEight
