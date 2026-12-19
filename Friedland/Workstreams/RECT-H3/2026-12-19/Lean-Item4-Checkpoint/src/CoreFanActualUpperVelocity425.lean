import CoreFanLowChartBudget313
import CoreFanRadialQuotLift424
import CoreFanPrescribedArc401

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Convert the old-support bilinear test in the actual marked radial
quotient into a prescribed physical conormal derivative. The selected
border contacts are used at their original labels. -/
theorem actual_upper_velocity425 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (S : Submodule ℂ (Fin a × Fin b → ℂ))
    (A : Fin r → Submodule ℂ (range T.mulVecLin))
    (B : Fin r → Submodule ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ))
    (f : (range T.mulVecLin) →ₗ[ℂ]
      Module.Dual ℂ (S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ))
    (hf : ∀ i (u : A i) (y : B i), f (u:range T.mulVecLin) y.val=0)
    (hA : ∀ i, T.mulVecLin.rangeRestrict (m.z i)∈A i)
    (hB : ∀ i (y : Fin a × Fin b → ℂ),
      y∈contactImage132 (literalBorderFirst365 m T i) (literalBorderHess365 m T i)
        (literalPairMatrix362 m i).mulVecLin →
      ∃ hy : y∈S, (⟨(rawRadialSpan313 (literalMarkPack294 m)).mkQ y,
        Submodule.mem_map_of_mem hy⟩ : S.map (rawRadialSpan313 (literalMarkPack294 m)).mkQ)∈B i) :
    ∃ D : Matrix (Fin a × Fin b) (Fin c) ℂ,
      (∀ i j, ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*D p j=0) ∧
      (∀ i, dotProductEquiv ℂ (Fin a × Fin b) (D *ᵥ m.z i) ∈
        (contactImage132 (literalBorderFirst365 m T i) (literalBorderHess365 m T i)
          (literalPairMatrix362 m i).mulVecLin).dualAnnihilator) ∧
      ∀ u (w : S), (D *ᵥ u) ⬝ᵥ w.val = f (T.mulVecLin.rangeRestrict u)
        ⟨(rawRadialSpan313 (literalMarkPack294 m)).mkQ w.val, Submodule.mem_map_of_mem w.property⟩ := by
  classical
  let R := rawRadialSpan313 (literalMarkPack294 m)
  obtain ⟨L,hLrad,hLS⟩ := lift_contact_quotient_form424 R S f
  let E := dotProductEquiv ℂ (Fin a × Fin b)
  let φ := E.symm.toLinearMap.comp (L.comp T.mulVecLin.rangeRestrict)
  let D := φ.toMatrix'
  have hD (u : Fin c → ℂ) : E (D *ᵥ u)=L (T.mulVecLin.rangeRestrict u) := by
    rw [LinearMap.toMatrix'_mulVec]
    exact E.apply_symm_apply _
  refine ⟨D,?_ ,?_ ,?_⟩
  · intro i j
    have hr : literalRadial302 (literalMarkPack294 m) i∈R := Submodule.subset_span ⟨i,rfl⟩
    have h := hLrad (T.mulVecLin.rangeRestrict (Pi.single j 1)) ⟨_,hr⟩
    rw [← hD,Matrix.mulVec_single_one] at h
    change (fun p => D p j) ⬝ᵥ literalRadial302 (literalMarkPack294 m) i=0 at h
    rw [dotProduct_comm] at h
    simpa only [literalRadial302,literalMarkOf_pack294,dotProduct] using h
  · intro i
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    obtain ⟨hyS,hyB⟩ := hB i y hy
    rw [hD]
    exact (hLS (T.mulVecLin.rangeRestrict (m.z i)) ⟨y,hyS⟩).trans
      (hf i ⟨_,hA i⟩ ⟨_,hyB⟩)
  · intro u w
    have h := DFunLike.congr_fun (hD u) w.val
    exact h.trans (hLS (T.mulVecLin.rangeRestrict u) w)

#print axioms actual_upper_velocity425
end
end RectangularH3.FortyEight.SmallWide
