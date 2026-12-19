import CoreFanPhysicalRecordCriterion372

/-! Kernel-block criterion for the charged *test* record. Gauge changes
do not address relations among projected physical crosses; their
complementary contribution and unchanged Gale lift are exact. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {K D V W T Z G : Type*} [Field K]
  [AddCommGroup D] [Module K D] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]
  [AddCommGroup Z] [Module K Z] [AddCommGroup G] [Module K G]

def physicalTestGauge375 (F : D →ₗ[K] V) (P : V →ₗ[K] W) :
    (V →ₗ[K] V) →ₗ[K] (D →ₗ[K] W) where
  toFun A := P.comp (A.comp F)
  map_add' := by intro A B; ext x; simp
  map_smul' := by intro a A; ext x; simp

/-- The quotient-basis variable fills precisely the complement of the
genuine relation block, including when the projected physical crosses
are not independent. The assumption tests only actual physical jets
on `ker F`, not on the whole record. -/
theorem physical_test_gauge_onto_iff375 (F : D →ₗ[K] V) (P : V →ₗ[K] W)
    (hP : Function.Surjective P) (d : T →ₗ[K] (D →ₗ[K] W)) :
    Function.Surjective (d.coprod (physicalTestGauge375 F P)) ↔
    (∀ Y : ker F →ₗ[K] W, ∃ u : T, (d u).comp (ker F).subtype = Y) := by
  constructor
  · intro h Y
    obtain ⟨E,hE⟩ := Y.exists_extend
    obtain ⟨⟨u,A⟩,hu⟩ := h E
    refine ⟨u,?_⟩
    ext x
    have hx : F x = 0 := mem_ker.mp x.property
    have hh := LinearMap.congr_fun hu (x : D)
    change d u x + P (A (F x)) = E x at hh
    simpa [hx,← LinearMap.congr_fun hE x] using hh
  · intro h Y
    obtain ⟨u,hu⟩ := h (Y.comp (ker F).subtype)
    let B : D →ₗ[K] W := Y - d u
    have hB : ker F ≤ ker B := by
      intro x hx
      have hh := LinearMap.congr_fun hu (⟨x,hx⟩ : ker F)
      exact mem_ker.mpr (sub_eq_zero.mpr hh.symm)
    let Bq := (ker F).liftQ B hB
    let Br := Bq.comp F.quotKerEquivRange.symm.toLinearMap
    obtain ⟨L,hL⟩ := Br.exists_extend
    obtain ⟨s,hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
    refine ⟨(u,s.comp L),?_⟩
    ext x
    have hx : F x ∈ range F := ⟨x,rfl⟩
    have hh := LinearMap.congr_fun hL (⟨F x,hx⟩ : range F)
    change L (F x) = Bq (F.quotKerEquivRange.symm ⟨F x,hx⟩) at hh
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at hh
    change d u x + P (s (L (F x))) = Y x
    rw [show P (s (L (F x))) = L (F x) from LinearMap.congr_fun hs _,hh]
    change d u x + (Y x - d u x) = Y x
    abel

omit [AddCommGroup D] [Module K D] in
/-- Freeze all new basis parameters during the Gale lift: this leaves
both the old vertical test and the actual flag jet literally unchanged. -/
theorem physical_test_gauge_freeze_gale375
    (gale : G →ₗ[K] T) (record : T →ₗ[K] W) (gauge : V →ₗ[K] W)
    (flag : T →ₗ[K] Z) (gaugeFlag : V →ₗ[K] Z) :
    let g := (LinearMap.inl K T V).comp gale
    (record.coprod gauge).comp g = record.comp gale ∧
      (flag.coprod gaugeFlag).comp g = flag.comp gale := by
  constructor <;> (ext x; simp)

#print axioms physical_test_gauge_onto_iff375
#print axioms physical_test_gauge_freeze_gale375
end
end RectangularH3.FortyEight.SmallWide
