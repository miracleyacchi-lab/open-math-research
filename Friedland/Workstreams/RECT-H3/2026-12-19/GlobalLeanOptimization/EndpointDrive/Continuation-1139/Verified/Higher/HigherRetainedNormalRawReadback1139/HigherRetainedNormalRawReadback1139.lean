import HigherRetainedRawCoordinate1139
import HigherRetainedNormalTarget1139
import SharedSpineActualPhysicalQLiteralRaw

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

private theorem higher_pi_dual_eval1139 {E : ℕ}
    (φ : Dual ℂ (Fin E → ℂ)) (y : Fin E → ℂ) :
    φ y = ∑ j, y j * (Pi.basisFun ℂ (Fin E)).dualBasis.equivFun φ j := by
  let B := Pi.basisFun ℂ (Fin E)
  have h : ∑ j, y j • B j = y := B.sum_repr y
  conv_lhs => rw [← h]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change y j * φ (B j) = y j * B.dualBasis.equivFun φ j
  rw [Basis.dualBasis_equivFun]

private theorem higher_rows_dual_annihilator1139
    {U : Type*} {E : ℕ} (A : Matrix U (Fin E) ℂ) :
    let e := (Pi.basisFun ℂ (Fin E)).dualBasis.equivFun
    (LinearMap.ker A.mulVecLin).map e.symm.toLinearMap =
      (Submodule.span ℂ (Set.range A.row)).dualAnnihilator := by
  dsimp only
  let e := (Pi.basisFun ℂ (Fin E)).dualBasis.equivFun
  have hPair (φ : Dual ℂ (Fin E → ℂ)) (i : U) : A.mulVec (e φ) i = φ (A.row i) :=
    (higher_pi_dual_eval1139 φ (A.row i)).symm
  ext φ
  change φ ∈ (LinearMap.ker A.mulVecLin).map e.symm.toLinearMap ↔ _
  constructor
  · rintro ⟨v,hv,hEq⟩
    have hcoord : e φ = v := by rw [← hEq]; exact e.apply_symm_apply v
    apply (Submodule.mem_dualAnnihilator _).mpr
    have hall : Submodule.span ℂ (Set.range A.row) ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [← hPair,hcoord]
      exact congrFun (LinearMap.mem_ker.mp hv) i
    intro x hx
    exact LinearMap.mem_ker.mp (hall hx)
  · intro hφ
    refine ⟨e φ,LinearMap.mem_ker.mpr (funext fun i => ?_),e.symm_apply_apply φ⟩
    change A.mulVec (e φ) i = 0
    rw [hPair]
    exact (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))

/-- On one genuine normalized radial quotient, the retained Schubert
frame is a frame in the actual raw pair-normal matrix, with one common
coordinate readback for all selected labels and the original evaluation
of Q. No separate choice of point or quotient enters. -/
theorem higher_retained_normal_same_raw_reference1139
    {a b r k E f : ℕ} {I J : Type*}
    (ex : Fin k ⊕ I ≃ Fin a) (ey : Fin k ⊕ J ≃ Fin b)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mark : Fin k ↪ Fin r)
    (Φ : Pair a b →ₗ[ℂ] (Fin E → ℂ)) (hΦ : Function.Surjective Φ)
    (hRad : radialSpan x y = LinearMap.ker Φ)
    (hx : ∀ i, x (mark i) = Pi.single (ex (.inl i)) 1)
    (hy : ∀ i, y (mark i) = Pi.single (ey (.inl i)) 1)
    (N : Fin k → Matrix (Fin E) (Fin f) ℂ)
    (hNinj : ∀ i, Function.Injective (N i).mulVec)
    (hN : ∀ i, LinearMap.range (N i).mulVecLin =
      LinearMap.ker (higherRetainedRows (higherRetainedFromRaw ex ey Φ) i).mulVecLin)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ)
    (hQ : eval (fun t => N t.1 t.2.1 t.2.2) Q ≠ 0) :
    ∃ (C : Matrix (Fin E) (Fin a × Fin b) ℂ)
      (Frame : Fin k → Matrix (Fin a × Fin b) (Fin f) ℂ),
      (∀ i, Function.Injective (Frame i).mulVec) ∧
      (∀ i, LinearMap.range (Frame i).mulVecLin =
        LinearMap.ker (rawPairNormalConstraint x y (mark i)).mulVecLin) ∧
      (∀ i j l, (C * Frame i) j l = N i j l) ∧
      eval (fun t => (C * Frame t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let e := (Pi.basisFun ℂ (Fin E)).dualBasis.equivFun
  let F (i : Fin k) := e.symm.toLinearMap.comp (N i).mulVecLin
  have hF (i : Fin k) : LinearMap.range (F i) =
      ((LinearMap.range (pairDLinear (x (mark i)) (y (mark i)))).map Φ).dualAnnihilator := by
    rw [show F i = e.symm.toLinearMap.comp (N i).mulVecLin from rfl,
      LinearMap.range_comp,hN,higher_rows_dual_annihilator1139]
    change (Submodule.span ℂ (Set.range
      (higherRetainedFromRaw ex ey Φ ∘ higherRetainedIncidentCell i))).dualAnnihilator = _
    rw [higher_retained_coordinate_readback1139 ex ey x y mark Φ hRad hx hy]
  have hEntry (i : Fin k) (j : Fin E) (l : Fin f) :
      e (F i (Pi.single l 1)) j = N i j l := by
    change e (e.symm ((N i).mulVec (Pi.single l 1))) j = N i j l
    rw [e.apply_symm_apply]
    simp [Matrix.mulVec_single]
  have hFQ : eval (fun t => e (F t.1 (Pi.single t.2.2 1)) t.2.1) Q ≠ 0 :=
    by simpa only [hEntry] using hQ
  obtain ⟨C,A,hi,hr,he,hq⟩ := physical_Q_reference_literal_raw_normal_kernel
    x y mark Φ hΦ hRad F (fun i => e.symm.injective.comp (hNinj i)) hF e Q hFQ
  exact ⟨C,A,hi,hr,fun i j l => (he i j l).trans (hEntry i j l),hq⟩

#print axioms higher_retained_normal_same_raw_reference1139
end RectangularH3.LowDeficit
