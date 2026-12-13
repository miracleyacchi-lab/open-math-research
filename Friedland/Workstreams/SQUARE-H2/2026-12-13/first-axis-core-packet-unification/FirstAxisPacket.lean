import ResearchVerification.Friedland.BoundedGrid
import ResearchVerification.Friedland.SatelliteTriangularTiles

/-! A single algebraic degeneration lemma for all first-axis packets.
This is an isolated source candidate, not a compiled or accepted proof.
The square matrix consists of actual selected rows from each packet;
selection, local residual realization, and tensor gluing are separate. -/

namespace ResearchVerification.Friedland.SquareH2.FirstAxisPacket

open Matrix MvPolynomial
open scoped BigOperators

variable {B : Type} [Fintype B] [LinearOrder B]
variable {U : B → Type} [∀ b,Fintype (U b)] [∀ b,DecidableEq (U b)]

/-- On a packet's own columns nothing changes; all other columns
are multiplied by a single parameter. -/
noncomputable def family (M : Matrix (Σ b,U b) (Σ b,U b) ℂ) :
    Matrix (Σ b,U b) (Σ b,U b) (MvPolynomial Unit ℂ) :=
  fun i j => if i.1=j.1 then C (M i j) else X () * C (M i j)

theorem evaluate_family (M : Matrix (Σ b,U b) (Σ b,U b) ℂ)
    (t : ℂ) (i j : Σ b,U b) :
    (family M).map (eval (fun _ : Unit => t)) i j =
      if i.1=j.1 then M i j else t * M i j := by
  classical
  by_cases h : i.1=j.1 <;> simp [family,h]

/-- All selected diagonal packet minors invertible implies a single
nonzero specialization of the full masked matrix is invertible.
No determinant expansion or powers of high degree are needed. -/
theorem exists_injective (M : Matrix (Σ b,U b) (Σ b,U b) ℂ)
    (hlocal : ∀ b, Function.Injective
      (SatelliteTriangularTiles.diagonalTile M b).mulVec) :
    ∃ t : ℂ, t ≠ 0 ∧ Function.Injective
      (fun i j => if i.1=j.1 then M i j else t * M i j :
        Matrix (Σ b,U b) (Σ b,U b) ℂ).mulVec := by
  classical
  let A := family M
  let A0 := A.map (eval (fun _ : Unit => (0 : ℂ)))
  have hzero (b d : B) (h : b < d) (i : U b) (j : U d) :
      A0 ⟨b,i⟩ ⟨d,j⟩=0 := by
    change ((family M).map (eval (fun _ : Unit => (0 : ℂ)))) ⟨b,i⟩ ⟨d,j⟩=0
    rw [evaluate_family]
    simp [ne_of_lt h]
  have hdiag (b : B) : SatelliteTriangularTiles.diagonalTile A0 b =
      SatelliteTriangularTiles.diagonalTile M b := by
    ext i j
    change ((family M).map (eval (fun _ : Unit => (0 : ℂ)))) ⟨b,i⟩ ⟨b,j⟩ =
      M ⟨b,i⟩ ⟨b,j⟩
    rw [evaluate_family]
    simp
  have hcols (b : B) :
      LinearIndependent ℂ (SatelliteTriangularTiles.diagonalTile A0 b).col := by
    rw [hdiag]
    exact Matrix.mulVec_injective_iff.mp (hlocal b)
  have hinj : Function.Injective A0.mulVec :=
    Matrix.mulVec_injective_iff.mpr
      (SatelliteTriangularTiles.columns_independent A0 hzero hcols)
  have hunit : IsUnit A0 := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet0 : A0.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A0).mp hunit)
  have hdet : A.det ≠ 0 := by
    intro h
    apply hdet0
    change (A.map (eval (fun _ : Unit => (0 : ℂ)))).det = 0
    rw [← RingHom.map_det, RingHom.mapMatrix_apply, h, map_zero]
  let Q : MvPolynomial Unit ℂ := X () * A.det
  have hQ : Q ≠ 0 := mul_ne_zero (X_ne_zero _) hdet
  obtain ⟨v,hv⟩ := BoundedGrid.Grid.nonvanishing Q Q.totalDegree hQ le_rfl
  let t : ℂ := (v ()).val
  have he : (fun i : Unit => ((v i).val : ℂ)) = (fun _ => t) := by
    funext i
    cases i
    rfl
  rw [he] at hv
  have hh : t * (A.map (eval (fun _ : Unit => t))).det ≠ 0 := by
    simpa only [Q,map_mul,eval_X,RingHom.map_det,RingHom.mapMatrix_apply] using hv
  have ht : t ≠ 0 := fun H => hh (by rw [H,zero_mul])
  have hD : (A.map (eval (fun _ : Unit => t))).det ≠ 0 :=
    fun H => hh (by rw [H,mul_zero])
  have hE : A.map (eval (fun _ : Unit => t)) =
      (fun i j => if i.1=j.1 then M i j else t * M i j :
        Matrix (Σ b,U b) (Σ b,U b) ℂ) := by
    ext i j
    exact evaluate_family M t i j
  refine ⟨t,ht,?_⟩
  rw [← hE]
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD))

#print axioms exists_injective

end ResearchVerification.Friedland.SquareH2.FirstAxisPacket
