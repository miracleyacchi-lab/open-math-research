import SharedSpineActualAllPairRankGuard
import SharedSpineSchubertGraph

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Read a full-size pivot from the kernel frame of the very same original
pair normal matrix used in the physical Schubert reference. -/
theorem actual_reference_pivots_from_kernel_frame
    {a b r f : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (i : Fin r) (F : Matrix (Fin a × Fin b) (Fin f) ℂ)
    (hF : Function.Injective F.mulVec)
    (hker : LinearMap.range F.mulVecLin =
      LinearMap.ker (rawPairNormalConstraint x y i).mulVecLin)
    (hdim : r+(a-1)+(b-1)+f = a*b) :
    ∃ (pr : Fin (r+(a-1)+(b-1)) ↪ MarkPairArm a b r)
      (pc : Fin (r+(a-1)+(b-1)) ↪ Fin a × Fin b),
      ((rawPairNormalConstraint x y i).submatrix pr pc).det ≠ 0 := by
  classical
  let A := rawPairNormalConstraint x y i
  change LinearMap.range F.mulVecLin = LinearMap.ker A.mulVecLin at hker
  have hF' : finrank ℂ (LinearMap.range F.mulVecLin) = f := by
    rw [LinearMap.finrank_range_of_inj hF,Module.finrank_pi,Fintype.card_fin]
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [← hker,hF',Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hA
  have hRank : A.rank = r+(a-1)+(b-1) := by
    change finrank ℂ (LinearMap.range A.mulVecLin) = _
    omega
  obtain ⟨κ,g,hg,hsp,hli⟩ := exists_linearIndependent' (K:=ℂ) Aᵀ.row
  let : Finite κ := Finite.of_injective _ hg
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r+(a-1)+(b-1) := by
    rw [← finrank_span_eq_card hli,hsp,← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_transpose,hRank]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let pc : Fin (r+(a-1)+(b-1)) ↪ Fin a × Fin b := ⟨g ∘ e, hg.comp e.injective⟩
  let B := A.submatrix _root_.id pc
  have hB : Function.Injective B.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    exact hli.comp e e.injective
  obtain ⟨pr,hpr⟩ := exists_pivot_rows B hB
  refine ⟨pr,pc,?_⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hpr
  exact isUnit_iff_ne_zero.mp hd

#print axioms actual_reference_pivots_from_kernel_frame
end RectangularH3.SharedSpine.Literal
