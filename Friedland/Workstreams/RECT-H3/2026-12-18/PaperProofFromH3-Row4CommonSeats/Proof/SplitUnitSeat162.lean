import SplitProjectedGate160
import SixOneCommonSurj140
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SmallWide.Split162
open Matrix MvPolynomial Submodule
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split159
open RectangularH3.FirstAxes.SixOne
noncomputable section
variable {r b s : ℕ}

/-- In a unit-only seat take the literal exterior labels, not artificial
receiver rows. One exact nonzero minor certifies the whole seat. -/
theorem unit_seat_local
    (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (own : Fin s ↪ Fin r) (units : Fin (b-s) ↪ Fin r)
    (disj : ∀ i j, own i ≠ units j) :
    ∃ p : RawVar r b → ℂ,
      span ℂ (Set.range (fun j : Fin (b-s) =>
        vecMul (fun i => p (units j,i))
          ((polyHead E (markRows own)).map (eval p))))=⊤ := by
  let M := markRows (b:=b) units * polyHead E (markRows own)
  have hn : M.det ≠ 0 := projected_gate_nonzero E own units disj
  have ex : ∃ p : RawVar r b → ℂ, eval p M.det ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun p => by rw [h,map_zero])
  obtain ⟨p,hp⟩ := ex
  have hdet : (M.map (eval p)).det ≠ 0 := by
    rwa [RingHom.map_det,RingHom.mapMatrix_apply] at hp
  let A := (M.map (eval p))ᵀ
  have hA : Function.Surjective A.mulVec := by
    apply Matrix.mulVec_surjective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have ha : A.det≠0 := by simpa only [A,Matrix.det_transpose] using hdet
    exact ha.isUnit
  have hr : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hA
  rw [Matrix.range_mulVecLin] at hr
  refine ⟨p,?_⟩
  have hc (j : Fin (b-s)) : A.col j = vecMul (fun i => p (units j,i))
      ((polyHead E (markRows own)).map (eval p)) := by
    funext i
    simp [A,M,markRows,rawPoly,Matrix.col,Matrix.vecMul,dotProduct,Matrix.mul_apply,mul_comm]
  have hh : A.col = _ := funext hc
  rwa [hh] at hr

#print axioms unit_seat_local
end
end RectangularH3.SmallWide.Split162
