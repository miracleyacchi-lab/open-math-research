import SixOneActualAllPivotGuard
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
noncomputable section

theorem actualD1EvenWeight_on_full_pivot {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (x : D1OwnerRaw k s → ℂ) (i : Fin 3)
    (l : Fin (d1ActualM k s (actualD1EvenOwner i)))
    (hx : MvPolynomial.eval x (actualD1AllPivotGuard hk hs) ≠ 0) :
    let d : ActualD1Label k s := ⟨actualD1EvenOwner i,l⟩
    let A := (actualD1PhysicalPivot hk d x).submatrix
      (actualD1PivotRowEquiv k s d.1) (actualD1EvenNeighborIndex hk hs i)
    let w := MvPolynomial.eval x ∘ actualD1LiteralRawWeight hk hs i l
    w ≠ 0 ∧ A.mulVec w=0 ∧ ∀ v, A.mulVec v=0 ↔ ∃ c : ℂ, v=c • w := by
  classical
  dsimp only
  let d : ActualD1Label k s := ⟨actualD1EvenOwner i,l⟩
  let er := actualD1PivotRowEquiv k s d.1
  let ec := actualD1EvenNeighborIndex hk hs i
  let A := (actualD1PhysicalPivot hk d x).submatrix er ec
  obtain ⟨hv,hp,_⟩ := actualD1AllPivotGuard_readback hk hs x hx
  have hA : Surjective A.mulVec := by
    intro z
    obtain ⟨y,hy⟩ := hp d (z ∘ er.symm)
    refine ⟨y ∘ ec,?_⟩
    rw [Matrix.submatrix_mulVec_equiv]
    have hye : (y ∘ ec) ∘ ec.symm = y := by funext j; simp
    rw [hye,hy]
    funext j
    simp
  have hLI : LinearIndependent ℂ fun j => A j :=
    Matrix.vecMul_injective_iff.mp (by
      obtain ⟨M,hM⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
      intro x' y' hxy
      have hh := congrArg (fun v => M.vecMul v) hxy
      change M.vecMul (A.vecMul x') = M.vecMul (A.vecMul y') at hh
      simpa only [Matrix.vecMul_vecMul,hM,Matrix.vecMul_one] using hh)
  obtain ⟨hnz,hker⟩ := pivotCofactor_spans A hLI
  obtain ⟨c,hc,he⟩ := rawEvenWeight_specializes x d.1 (d.1+1) (d.1+2)
    (actualD1OwnerRow hk (d.1+1) ∘ actualD1FullRowIndex hk (d.1+1))
    (actualD1OwnerRow hk (d.1+2) ∘ actualD1FullRowIndex hk (d.1+2))
    (actualD1OwnerMarkPos hk d)
    (fun j => actualD1OwnerMarkPos hk (actualD1Neighbor k s d (ec j))) er
    (hv (d.1+1)) (hv (d.1+2))
  change MvPolynomial.eval x ∘ actualD1LiteralRawWeight hk hs i l = c • pivotCofactor A at he
  change (MvPolynomial.eval x ∘ actualD1LiteralRawWeight hk hs i l) ≠ 0 ∧
    A.mulVec (MvPolynomial.eval x ∘ actualD1LiteralRawWeight hk hs i l) = 0 ∧ _
  rw [he]
  refine ⟨smul_ne_zero hc hnz,by rw [Matrix.mulVec_smul,pivotCofactor_in_ker,smul_zero],?_⟩
  intro v
  rw [hker v]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z*c⁻¹,?_⟩
    rw [smul_smul,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  · rintro ⟨z,rfl⟩
    exact ⟨z*c,smul_smul _ _ _⟩

end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1EvenWeight_on_full_pivot
