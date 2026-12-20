import SharedSpineActualOutsideRelabel

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix

/-- A fixed ordered set of w kept labels can witness the full actual
restriction rank for an outside mark's chart.  The witness is just a
relabeling of the same original raw roster: the local outside point and
normal coefficients are unchanged, and the raw rank and nullspace
read back literally. This supplies the individual nonvanishing witness
used for that label before taking a common product. -/
theorem actual_outside_fixed_roster_at_vandermonde
    {a b c r w : ℕ} (hcr : c≤r)
    (i : Fin (r+1)) (j : Fin w ↪ Fin (r+1)) (hji : ∀ t, j t ≠ i)
    (u : Fin (r+1) → ℂ) (hu : Function.Injective u)
    (x : Fin (r+1) → Fin a → ℂ) (y : Fin (r+1) → Fin b → ℂ)
    (N : RawIndex a b c → ℂ) (U : Submodule ℂ (Vel a b))
    (hN : originalNormalMatrix x y (fun l k => u l ^ k.val) *ᵥ N = 0)
    (hrank : finrank ℂ (LinearMap.range
      (((pairDLinear (x i) (y i)).comp U.subtype).dualMap.comp (rawNormal N))) = w) :
    let z : Fin (r+1) → Fin c → ℂ := fun l k => u l ^ k.val
    ∃ σ : Equiv.Perm (Fin (r+1)), σ i = i ∧
      originalNormalMatrix (x ∘ σ) (y ∘ σ) (z ∘ σ) *ᵥ N = 0 ∧
      (originalNormalMatrix (x ∘ σ) (y ∘ σ) (z ∘ σ)).rank =
        (originalNormalMatrix x y z).rank ∧
      LinearIndependent ℂ (fun t =>
        (((pairDLinear ((x ∘ σ) i) ((y ∘ σ) i)).comp U.subtype).dualMap.comp (rawNormal N))
          ((z ∘ σ) (j t))) := by
  dsimp only
  obtain ⟨j',hj'i,hLI⟩ := actual_outside_selected_of_vandermonde hcr i u hu
    (rawNormal N) (x i) (y i) U hrank
  obtain ⟨σ,hσi,hσj⟩ := actual_outside_relabel_selected i j j' hji hj'i
  let z : Fin (r+1) → Fin c → ℂ := fun l k => u l ^ k.val
  have ⟨hσrank,hσkernel⟩ := actual_normal_relabel_rank_kernel x y z N σ
  refine ⟨σ,hσi,hσkernel.mpr hN,hσrank,?_⟩
  simpa only [Function.comp_apply,hσi,hσj,z] using hLI

#print axioms actual_outside_fixed_roster_at_vandermonde
end RectangularH3.SharedSpine.Literal
