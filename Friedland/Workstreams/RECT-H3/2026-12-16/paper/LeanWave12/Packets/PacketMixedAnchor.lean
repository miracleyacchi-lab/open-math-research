import PacketMixedSuppression

namespace RectangularH3.Packet
noncomputable section
variable {a b c r : ℕ} {J : Type*} [Fintype J]

/-- Restore a kernel anchor after the non-anchor crossed products have
been obtained in the same limiting tangent space. -/
theorem restore_anchor
    (x f V W : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s d : Fin r → ℂ) (p : Plan J x f s)
    (u : J → ℂ) (hu : u ∈ charges x y z f s p)
    (j : J) (hj : u j≠0)
    (hOther : ∀ i, i≠j → u i=0 ∨
      innerDrift y z s V d (p.eval i) (p.mid i) ∈ mixedStage x f V W y z s d) :
    innerDrift y z s V d (p.eval j) (p.mid j) ∈ mixedStage x f V W y z s d := by
  classical
  let S := mixedStage x f V W y z s d
  let Q (i : J) := u i • innerDrift y z s V d (p.eval i) (p.mid i)
  have h₁ : (∑ i, Q i) ∈ S := mixed_filled x f V W y z s d p u hu
  have h₂ : (∑ i ∈ Finset.univ.erase j, Q i) ∈ S := by
    refine S.sum_mem fun i hi => ?_
    rcases hOther i (Finset.ne_of_mem_erase hi) with hz | hv
    · simp [Q,hz]
    · exact S.smul_mem _ hv
  have h₃ := S.sub_mem h₁ h₂
  rw [← Finset.sum_erase_add _ (fun a => Q a) (Finset.mem_univ j), add_sub_cancel_left] at h₃
  have h₄ := S.smul_mem (u j)⁻¹ h₃
  change (u j)⁻¹ • (u j • innerDrift y z s V d (p.eval j) (p.mid j)) ∈ S at h₄
  rwa [inv_smul_smul₀ hj] at h₄

#print axioms restore_anchor
end
end RectangularH3.Packet
