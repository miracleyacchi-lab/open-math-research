import ThirdOmission29

/-! Modulo *all* radials, the true projected motions on the complement
    of any independent third-axis list generate the entire contact sum.
    This gives a rank budget, valid without independently sampled planes. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r p N H : ℕ}

def motion29 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  ((jacKernel28 z).map (component28 z i)).map (radialSpan28 z).mkQ

theorem erased_span29 (z : TripleMarks28 r a b c → ℂ)
    (t : Fin p ↪ Fin r) (out : Fin N ↪ Fin r) (ho : (Set.range t)ᶜ = Set.range out)
    (ht : LinearIndependent ℂ (zMark29 z ∘ t)) :
    (trueSpace28 z).map (radialSpan28 z).mkQ = ⨆ j, motion29 z (out j) := by
  let S := (⨆ j, motion29 z (out j)).comap (radialSpan28 z).mkQ
  have hR : radialSpan28 z ≤ S := Submodule.le_comap_mkQ _ _
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine sup_le hR (iSup_le ?_)
    intro i
    rintro _ ⟨u,hu,rfl⟩
    apply recover_omitted29 z t ht S hR u hu _ i
    intro l hl
    obtain ⟨j,rfl⟩ := (show l ∈ Set.range out by rw [← ho]; exact hl)
    apply Submodule.mem_comap.mpr
    exact (le_iSup (fun j => motion29 z (out j)) j) ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · apply iSup_le
    intro j
    exact Submodule.map_mono ((le_iSup (fun l =>
      (jacKernel28 z).map (component28 z l)) (out j)).trans le_sup_right)

theorem total_rank29 {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype I] (S : I → Submodule ℂ V) :
    finrank ℂ (⨆ i, S i : Submodule ℂ V) ≤ ∑ i, finrank ℂ (S i) := by
  classical
  let F : (∀ i, S i) →ₗ[ℂ] V := ∑ i, (S i).subtype.comp (LinearMap.proj i)
  have h : (⨆ i, S i) ≤ LinearMap.range F := by
    refine iSup_le ?_
    intro i y hy
    refine ⟨Pi.single i (⟨y,hy⟩ : S i),?_⟩
    unfold F
    rw [LinearMap.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hb := (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le F)
  rwa [Module.finrank_pi_fintype] at hb

theorem erased_budget29 (z : TripleMarks28 r a b c → ℂ)
    (t : Fin p ↪ Fin r) (out : Fin N ↪ Fin r) (ho : (Set.range t)ᶜ = Set.range out)
    (ht : LinearIndependent ℂ (zMark29 z ∘ t))
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hd : finrank ℂ (trueSpace28 z) = r + H) :
    H ≤ ∑ j, finrank ℂ (motion29 z (out j)) := by
  have he : finrank ℂ (radialSpan28 z) = r := by
    unfold radialSpan28
    rw [finrank_span_eq_card hr,Fintype.card_fin]
  have hs := quotient_above28 (trueSpace28 z) (radialSpan28 z) le_sup_left
  rw [erased_span29 z t out ho ht,he,hd] at hs
  have h := total_rank29 (fun j => motion29 z (out j))
  omega

#print axioms erased_span29
#print axioms total_rank29
#print axioms erased_budget29
end
end RectangularH3.FortyEight
