import SharedSpineActualThirdSpanGuard
import SharedSpineActualOutsideRelabel

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- At an actual point with full punctured third-axis span, construct a
witness for the fixed ordered outside restriction minor. No normal is
replaced: only the actual mark labels are permuted, fixing the outside mark. -/
theorem actual_outside_fixed_rows_of_third_span
    {a b c r w : ℕ} (i : Fin r) (j : Fin w ↪ Fin r) (hji : ∀ t, j t ≠ i)
    (z : Fin r → Fin c → ℂ)
    (hz : Submodule.span ℂ (Set.range (fun l : {l : Fin r // l ≠ i} => z l.val)) = ⊤)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (N : RawIndex a b c → ℂ) (U : Submodule ℂ (Vel a b))
    (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (hr : finrank ℂ (LinearMap.range
      (((pairDLinear (x i) (y i)).comp U.subtype).dualMap.comp (rawNormal N))) = w) :
    ∃ (σ : Equiv.Perm (Fin r)) (rows : Fin w → U), σ i = i ∧
      originalNormalMatrix (x ∘ σ) (y ∘ σ) (z ∘ σ) *ᵥ N = 0 ∧
      (originalNormalMatrix (x ∘ σ) (y ∘ σ) (z ∘ σ)).rank =
        (originalNormalMatrix x y z).rank ∧
      Matrix.det (Matrix.of (fun k l : Fin w => rawNormal N ((z ∘ σ) (j l))
        (pairD ((x ∘ σ) i) (rows k).val.1 ((y ∘ σ) i) (rows k).val.2))) ≠ 0 := by
  classical
  let D := (((pairDLinear (x i) (y i)).comp U.subtype).dualMap.comp (rawNormal N))
  obtain ⟨j',hji',hLI⟩ := actual_outside_selected_of_third_span i z hz U D hr
  obtain ⟨σ,hσi,hσj⟩ := actual_outside_relabel_selected i j j' hji hji'
  let L : (Fin w → ℂ) →ₗ[ℂ] Dual ℂ U := Fintype.linearCombination ℂ (D ∘ z ∘ j')
  have hL : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.mp hLI
  let E (k : Fin w) : Dual ℂ (Fin w → ℂ) := LinearMap.proj k
  have hs : ∀ k, ∃ v : Dual ℂ (Dual ℂ U), L.dualMap v = E k :=
    fun k => LinearMap.dualMap_surjective_of_injective hL (E k)
  choose b hb using hs
  let rows (k : Fin w) : U := (Module.evalEquiv ℂ U).symm (b k)
  have h1 (k l : Fin w) : D (z (j' l)) (rows k) = (1 : Matrix (Fin w) (Fin w) ℂ) k l := by
    rw [Module.apply_evalEquiv_symm_apply]
    have h := DFunLike.congr_fun (hb k) (Pi.single l (1 : ℂ))
    change b k (L (Pi.single l 1)) = ((Pi.single l (1 : ℂ) : Fin w → ℂ) k) at h
    simp only [L,Fintype.linearCombination_apply_single,Function.comp_apply,one_smul] at h
    simpa [Matrix.one_apply,Pi.single_apply,eq_comm] using h
  obtain ⟨hR,hK⟩ := actual_normal_relabel_rank_kernel x y z N σ
  refine ⟨σ,rows,hσi,hK.mpr hN,hR,?_⟩
  have hM : Matrix.of (fun k l : Fin w => rawNormal N ((z ∘ σ) (j l))
      (pairD ((x ∘ σ) i) (rows k).val.1 ((y ∘ σ) i) (rows k).val.2)) = 1 := by
    ext k l
    simp only [Matrix.of_apply,Function.comp_apply,hσi,hσj]
    exact h1 k l
  rw [hM,Matrix.det_one]
  exact one_ne_zero

#print axioms actual_outside_fixed_rows_of_third_span
end RectangularH3.SharedSpine.Literal
