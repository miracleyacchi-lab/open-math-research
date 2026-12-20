import SixOneActualAllLabelPivot
import SixOneActualSourceStackOpen
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
open scoped BigOperators
noncomputable section

abbrev D1OwnerRaw (k s : ℕ) := Fin 6 × Fin (3*k+s) × Fin (3*k+s)
abbrev D1DistinctOwners := {q : Fin 6 × Fin 6 // q.1 ≠ q.2}

/-- One common polynomial, not an independent choice of frames for each label. -/
def actualD1AllPivotGuard {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) :
    MvPolynomial (D1OwnerRaw k s) ℂ :=
  (∏ g : Fin 6, (rawOwnerFrame (B:=Fin (3*k+s)) g).det) *
  (∏ d : ActualD1Label k s, actualD1PivotMinor hk hs d) *
  ∏ q : D1DistinctOwners, actualD1StackNumerator (s:=s) hk q.val.1 q.val.2

theorem actualD1AllPivotGuard_ne {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) :
    actualD1AllPivotGuard hk hs ≠ 0 := by
  classical
  exact mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun g _ => rawOwnerFrame_det_ne g)
    (Finset.prod_ne_zero_iff.mpr fun d _ => actualD1PivotMinor_ne_zero hk hs d))
    (Finset.prod_ne_zero_iff.mpr fun q _ => actualD1StackNumerator_ne_zero hk q.property)

theorem actualD1PhysicalPivot_minor_ne {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (x : D1OwnerRaw k s → ℂ) (d : ActualD1Label k s)
    (h₁ : eval x (rawOwnerFrame (B:=Fin (3*k+s)) (d.1+1)).det ≠ 0)
    (h₂ : eval x (rawOwnerFrame (B:=Fin (3*k+s)) (d.1+2)).det ≠ 0)
    (h : eval x (actualD1PivotMinor hk hs d) ≠ 0) :
    (((actualD1PhysicalPivot hk d x).submatrix id (actualD1PivotSelected hk hs d)).det) ≠ 0 := by
  classical
  let t : ActualD1PivotRows k s d.1 → ℂ := Sum.elim
    (fun _ => (eval x (rawOwnerFrame (B:=Fin (3*k+s)) (d.1+1)).det)^2)
    (fun _ => (eval x (rawOwnerFrame (B:=Fin (3*k+s)) (d.1+2)).det)^2)
  have hread : (actualD1PivotNumerator hk d).map (eval x) =
      Matrix.diagonal t * actualD1PhysicalPivot hk d x := rawFullPivot_readback x _ _ _ _ _ _ _ h₁ h₂
  unfold actualD1PivotMinor at h
  rw [RingHom.map_det,RingHom.mapMatrix_apply,← Matrix.submatrix_map,hread] at h
  have hsub : (Matrix.diagonal t * actualD1PhysicalPivot hk d x).submatrix id
      (actualD1PivotSelected hk hs d) = Matrix.diagonal t *
        (actualD1PhysicalPivot hk d x).submatrix id (actualD1PivotSelected hk hs d) := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hsub,Matrix.det_mul] at h
  exact (mul_ne_zero_iff.mp h).2

theorem actualD1PhysicalPivot_onto {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (x : D1OwnerRaw k s → ℂ) (d : ActualD1Label k s)
    (h₁ : eval x (rawOwnerFrame (B:=Fin (3*k+s)) (d.1+1)).det ≠ 0)
    (h₂ : eval x (rawOwnerFrame (B:=Fin (3*k+s)) (d.1+2)).det ≠ 0)
    (h : eval x (actualD1PivotMinor hk hs d) ≠ 0) :
    Surjective (actualD1PhysicalPivot hk d x).mulVec := by
  classical
  let A := actualD1PhysicalPivot hk d x
  let sel := actualD1PivotSelected hk hs d
  have hM : Surjective (A.submatrix id sel).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (actualD1PhysicalPivot_minor_ne hk hs x d h₁ h₂ h).isUnit)
  have hr : LinearMap.range (A.submatrix id sel).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hM
  rw [Matrix.range_mulVecLin] at hr
  change Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin]
  apply top_unique
  rw [← hr]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨sel j,rfl⟩

/-- Read back the all-label rank and both owner projection restrictions
at the *same* owner raw point. -/
theorem actualD1AllPivotGuard_readback {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (x : D1OwnerRaw k s → ℂ) (h : eval x (actualD1AllPivotGuard hk hs) ≠ 0) :
    (∀ g, eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det ≠ 0) ∧
    (∀ d : ActualD1Label k s, Surjective (actualD1PhysicalPivot hk d x).mulVec) ∧
    (∀ u g : Fin 6, u ≠ g →
      Surjective ((rawOwnerProjection x g (actualD1OwnerRow hk g)).domRestrict
        (LinearMap.ker (rawOwnerProjection x u (actualD1OwnerRow hk u))))) := by
  classical
  simp only [actualD1AllPivotGuard,map_mul,map_prod] at h
  obtain ⟨h₁₂,h₃⟩ := mul_ne_zero_iff.mp h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₁₂
  have hv g := Finset.prod_ne_zero_iff.mp h₁ g (Finset.mem_univ g)
  refine ⟨hv,fun d => actualD1PhysicalPivot_onto hk hs x d (hv (d.1+1)) (hv (d.1+2))
    (Finset.prod_ne_zero_iff.mp h₂ d (Finset.mem_univ d)),?_⟩
  intro u g hu
  let q : D1DistinctOwners := ⟨(u,g),hu⟩
  exact rawOwnerPairNumerator_restrict_onto x u g
    (actualD1OwnerRow hk u) (actualD1OwnerRow hk g) (actualD1StackCols hk u g) (hv u) (hv g)
    (Finset.prod_ne_zero_iff.mp h₃ q (Finset.mem_univ q))

/-- Extend the single owner-guard product to the exact common physical
variables (owner frames, label coordinates, and third frames). -/
def actualD1AllPivotGuardOnPhysical {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3) :
    MvPolynomial (SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s)
      (Fin (2*(3*k+s)+U-1))) ℂ :=
  rename Sum.inl (actualD1AllPivotGuard hk hs)

theorem actualD1AllPivotGuardOnPhysical_ne {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3) :
    actualD1AllPivotGuardOnPhysical (U:=U) hk hs ≠ 0 := by
  intro hz
  exact actualD1AllPivotGuard_ne hk hs
    (rename_injective _ Sum.inl_injective (hz.trans (map_zero _).symm))

theorem actualD1AllPivotGuardOnPhysical_read {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (p : SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s)
      (Fin (2*(3*k+s)+U-1)) → ℂ)
    (h : eval p (actualD1AllPivotGuardOnPhysical (U:=U) hk hs) ≠ 0) :
    eval (p ∘ Sum.inl) (actualD1AllPivotGuard hk hs) ≠ 0 := by
  simpa only [actualD1AllPivotGuardOnPhysical,eval_rename] using h

end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1AllPivotGuard_ne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1AllPivotGuard_readback

#print axioms RectangularH3.FirstAxes.SixOne.actualD1AllPivotGuardOnPhysical_ne
