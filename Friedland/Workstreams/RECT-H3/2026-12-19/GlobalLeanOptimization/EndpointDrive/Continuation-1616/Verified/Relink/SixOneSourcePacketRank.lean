import SixOneSourceOnlyRawMinor
import SixOneD1ClusterMinor
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module
open scoped BigOperators
noncomputable section

private theorem sourceOnly_group_sum {P T : Type*} [Fintype P] [DecidableEq T]
    (group : P → T) (t : T) (f : P → ℂ) :
    (∑ j : P, if t = group j then f j else 0) = ∑ j : {p // group p=t}, f j.val := by
  classical
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro j hj
    have hn : t ≠ group j := fun he => hj ⟨⟨j,he.symm⟩,rfl⟩
    simp [hn]
  · intro j
    simp [j.property]

theorem sourceOnly_packet_rank_of_Cauchy_rows {I T L P N : Type*}
    [Fintype I] [Fintype T] [DecidableEq T] [Fintype L] [Fintype P] [DecidableEq P] [Fintype N]
    (ev : P → L) (nb : P → N → L) (rate w : P → N → ℂ)
    (Y : I → L → ℂ) (Z : L → T → ℂ) (group : P → T)
    (axis : (t : T) → ({p // group p=t} ⊕ {p // group p=t}) → I)
    (u W speed : P → ℂ)
    (hz : ∀ d, Z (ev d) = Pi.single (group d) 1)
    (hm : ∀ d i, (∑ j, Y i (nb d j) * rate d j * w d j) =
       ∑ h, (W h / (u h-u d)) * (speed h-speed d) * Y i (ev h))
    (hminor : ∀ t, (d1ClusterMinor (fun j : {p // group p=t} => j.val)
      (fun i h => W h / (u h-u i.val)) speed (fun h c => Y (axis t c) (ev h))).det ≠ 0) :
    finrank ℂ (LinearMap.range
      ((sourceOnlyPhysicalMatrix Y Z ev nb rate w).submatrix id (Sum.map ev id)).mulVecLin) =
      2 * Fintype.card P := by
  classical
  let M := (sourceOnlyPhysicalMatrix Y Z ev nb rate w).submatrix id (Sum.map ev id)
  have hin : Function.Injective M.mulVec := by
    intro a b hab
    let D (t : T) := d1ClusterMinor (fun j : {p // group p=t} => j.val)
      (fun i h => W h / (u h-u i.val)) speed (fun h c => Y (axis t c) (ev h))
    have hbin (t : T) : Function.Injective (D t).transpose.mulVec := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact (hminor t).isUnit)
    let pick (t : T) (x : P ⊕ P → ℂ) : ({p // group p=t} ⊕ {p // group p=t}) → ℂ :=
      x ∘ Sum.map Subtype.val Subtype.val
    have hcalc (t : T) (c : {p // group p=t} ⊕ {p // group p=t}) (x : P ⊕ P → ℂ) :
        M.mulVec x (axis t c,t) = (D t).transpose.mulVec (pick t x) c := by
      simp only [mulVec,dotProduct,Fintype.sum_sum_type]
      congr 1
      · simp only [M, Matrix.submatrix_apply,id_eq,Sum.map_inl,sourceOnlyPhysicalMatrix,
          Matrix.fromCols_apply_inl, Matrix.of_apply, Matrix.transpose_apply,D,d1ClusterMinor,pick,
          Function.comp_apply,Sum.map_inl,hz,Pi.single_apply]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        apply sourceOnly_group_sum
      · simp only [M, Matrix.submatrix_apply,id_eq,Sum.map_inr,sourceOnlyPhysicalMatrix,
          Matrix.fromCols_apply_inr, Matrix.of_apply, Matrix.transpose_apply,D,d1ClusterMinor,pick,
          Function.comp_apply,Sum.map_inr,hm,hz,Pi.single_apply]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        apply sourceOnly_group_sum
    have heq (t : T) : pick t a = pick t b := hbin t (by
      funext c
      exact (hcalc t c a).symm.trans ((congrFun hab (axis t c,t)).trans (hcalc t c b)))
    funext p
    cases p with
    | inl p => exact congrFun (heq (group p)) (Sum.inl ⟨p,rfl⟩)
    | inr p => exact congrFun (heq (group p)) (Sum.inr ⟨p,rfl⟩)
  let eq := LinearEquiv.ofInjective M.mulVecLin hin
  change finrank ℂ (LinearMap.range M.mulVecLin) = _
  rw [← eq.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,two_mul]
end
end RectangularH3.FirstAxes.SixOne
