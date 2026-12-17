import ProjectiveMovingFlag110
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Availability on the *same* physical arc: rank at a maximal-rank base point
persists for rational polynomial matrix charts. Compression at the base point
produces the nonzero polynomial guard without assuming a family of pivots. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section

variable {K : Type*} [Field K]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

private theorem exists_rank_compression (A : Matrix I J K) :
    ∃ (P : Matrix (Fin A.rank) I K) (Q : Matrix J (Fin A.rank) K), P * A * Q = 1 := by
  classical
  let S := LinearMap.range A.mulVecLin
  let e : S ≃ₗ[K] (Fin A.rank → K) := (Module.finBasis K S).equivFun
  obtain ⟨l, hl⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨r, hr⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    A.mulVecLin.range_rangeRestrict
  let P := LinearMap.toMatrix' (e.toLinearMap.comp l)
  let Q := LinearMap.toMatrix' (r.comp e.symm.toLinearMap)
  refine ⟨P, Q, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_one]
  change (Matrix.toLin' P).comp ((Matrix.toLin' A).comp (Matrix.toLin' Q)) = _
  -- Only the two constant linear maps, not the arc, are split.
  unfold P Q
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  have hright : A.mulVecLin.rangeRestrict (r (e.symm x)) = e.symm x :=
    DFunLike.congr_fun hr (e.symm x)
  have hleft : l (S.subtype (e.symm x)) = e.symm x := DFunLike.congr_fun hl (e.symm x)
  have hh : A.mulVecLin (r (e.symm x)) = S.subtype (e.symm x) :=
    congrArg (fun y : S => (y : I → K)) hright
  rw [hh, hleft, e.apply_symm_apply]

/-- The lower rank open is constructed from the actual polynomial matrix.
No need for a pivot minor on a separately supplied flag. -/
theorem polynomial_arc_rank_at_least (A : Matrix I J K[X]) :
    ∃ q : K[X], q.eval 0 ≠ 0 ∧ ∀ t, q.eval t ≠ 0 →
      (atParam A 0).rank ≤ (atParam A t).rank := by
  classical
  let A₀ := atParam A 0
  obtain ⟨P,Q,h⟩ := exists_rank_compression A₀
  let B := P.map C * A * Q.map C
  have he (t : K) : B.det.eval t = (P * atParam A t * Q).det := by
    rw [eval_det]
    unfold B
    rw [atParam_mul, atParam_mul, atParam_const, atParam_const]
  refine ⟨B.det, ?_, fun t ht => ?_⟩
  · rw [he, show atParam A 0 = A₀ from rfl, h, Matrix.det_one]
    exact one_ne_zero
  have hb := rank_of_det_ne_zero (he t ▸ ht)
  rw [Fintype.card_fin] at hb
  exact hb.ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- An explicit cleared chart of a physical arc and a rank upper bound
at its base point supply the rank guard consumed by MovingFlag110. -/
theorem rank_open_of_cleared_arc (bu : Basis J K U) (bv : Basis I K V)
    (F : K → U →ₗ[K] V) (A : Matrix I J K[X]) (d g : K[X])
    (hd : d.eval 0 ≠ 0) (hg : g.eval 0 ≠ 0)
    (hchart : ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 →
      atParam A t = d.eval t • LinearMap.toMatrix bu bv (F t))
    (hmax : ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 →
      finrank K (LinearMap.range (F t)) ≤ finrank K (LinearMap.range (F 0))) :
    ArcRankOpen (fun t => finrank K (LinearMap.range (F t))) := by
  classical
  have hr (t : K) (htd : d.eval t ≠ 0) (htg : g.eval t ≠ 0) :
      (atParam A t).rank = finrank K (LinearMap.range (F t)) := by
    rw [hchart t htd htg, rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero htd), rank_eq_finrank_range_toLin _ bv bu,
      Matrix.toLin_toMatrix]
  obtain ⟨p,hp,hpR⟩ := polynomial_arc_rank_at_least A
  refine ⟨d * (g*p), ?_, ?_⟩
  · simp only [Polynomial.eval_mul, mul_ne_zero_iff]
    exact ⟨hd,hg,hp⟩
  intro t ht
  simp only [Polynomial.eval_mul, mul_ne_zero_iff] at ht
  have h := hpR t ht.2.2
  rw [hr 0 hd hg, hr t ht.1 ht.2.1] at h
  exact (hmax t ht.1 ht.2.1).antisymm h


variable {B T H M N : Type*}
  [AddCommGroup B] [Module K B] [AddCommGroup T] [Module K T]
  [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K T]
  [Fintype H] [Fintype M] [Fintype N] [DecidableEq N]

private def stackNumerator (A : Matrix I J K[X]) (X : Matrix M J K) (d : K[X]) :
    Matrix (I ⊕ M) J K[X] :=
  Matrix.of fun i j => Sum.elim (fun i => A i j) (fun k => d * C (X k j)) i

private def markedNumerator (A : Matrix I J K[X]) (X : Matrix M J K) (Y : Matrix M N K)
    (d : K[X]) : Matrix (I ⊕ M) (J ⊕ N) K[X] :=
  Matrix.fromBlocks A 0 (Matrix.of fun i j => d * C (X i j))
    (Matrix.of fun i j => d * C (Y i j))

/-- The three rank guards of the actual flags follow from one rational
chart of the bordered contact coefficient matrix. The other blocks
are the fixed literal quotient projections. Upper bounds at the same
point, and genuine support containment, are still explicit premises. -/
theorem actual_flags_from_cleared_chart [Infinite K]
    (bu : Basis J K U) (bb : Basis I K B) (bv : Basis M K V) (bt : Basis N K T)
    (F : K → U →ₗ[K] B) (X : U →ₗ[K] V) (Y : H → T →ₗ[K] V)
    (P : K → Submodule K (Module.Dual K V))
    (A : Matrix I J K[X]) (d g : K[X])
    (hd : d.eval 0 ≠ 0) (hg : g.eval 0 ≠ 0)
    (hchart : ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 →
      atParam A t = d.eval t • LinearMap.toMatrix bu bb (F t))
    (hmax : ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 →
      finrank K (LinearMap.range (F t)) ≤ finrank K (LinearMap.range (F 0)) ∧
      finrank K (LinearMap.range ((F t).prod X)) ≤
        finrank K (LinearMap.range ((F 0).prod X)) ∧
      ∀ h, finrank K (LinearMap.range (markedFlagStack (F t) X (Y h))) ≤
        finrank K (LinearMap.range (markedFlagStack (F 0) X (Y h))))
    (hP : ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 → P t ≤ outerContactFlag (F t) X) :
    ∃ q : K[X], q.eval 0 ≠ 0 ∧ ∀ t, q.eval t ≠ 0 →
      (d*g).eval t ≠ 0 ∧ P t ≤ outerContactFlag (F t) X ∧
      finrank K (outerContactFlag (F t) X) = finrank K (outerContactFlag (F 0) X) ∧
      ∀ h, innerContactFlag (F t) X (Y h) ≤ outerContactFlag (F t) X ∧
        finrank K (innerContactFlag (F t) X (Y h)) =
          finrank K (innerContactFlag (F 0) X (Y h)) := by
  classical
  have hS : ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 →
      atParam (stackNumerator A (LinearMap.toMatrix bu bv X) d) t =
        d.eval t • LinearMap.toMatrix bu (bb.prod bv) ((F t).prod X) := by
    intro t ht hg'
    ext i j
    cases i with
    | inl i =>
      have h := congrFun (congrFun (hchart t ht hg') i) j
      simpa [stackNumerator, atParam, LinearMap.toMatrix_apply] using h
    | inr i =>
      simp [stackNumerator, atParam, LinearMap.toMatrix_apply]
  have hY : ∀ h t, d.eval t ≠ 0 → g.eval t ≠ 0 →
      atParam (markedNumerator A (LinearMap.toMatrix bu bv X)
        (LinearMap.toMatrix bt bv (Y h)) d) t =
        d.eval t • LinearMap.toMatrix (bu.prod bt) (bb.prod bv)
          (markedFlagStack (F t) X (Y h)) := by
    intro h t ht hg'
    ext i j
    cases i <;> cases j
    · rename_i i j
      have he := congrFun (congrFun (hchart t ht hg') i) j
      simpa [markedNumerator, atParam, LinearMap.toMatrix_apply, markedFlagStack,
        LinearMap.coprod_apply] using he
    all_goals simp [markedNumerator, atParam, LinearMap.toMatrix_apply, markedFlagStack,
      LinearMap.coprod_apply]
  apply same_arc_actual_flag_open F X Y P (d*g) (by simp [hd,hg])
    (fun t ht => hP t (mul_ne_zero_iff.mp (by simpa only [Polynomial.eval_mul] using ht)).1
      (mul_ne_zero_iff.mp (by simpa only [Polynomial.eval_mul] using ht)).2)
  · exact rank_open_of_cleared_arc bu bb F A d g hd hg hchart
      (fun t ht hg' => (hmax t ht hg').1)
  · exact rank_open_of_cleared_arc bu (bb.prod bv) (fun t => (F t).prod X) _ d g hd hg hS
      (fun t ht hg' => (hmax t ht hg').2.1)
  · intro h
    exact rank_open_of_cleared_arc (bu.prod bt) (bb.prod bv)
      (fun t => markedFlagStack (F t) X (Y h)) _ d g hd hg (hY h)
      (fun t ht hg' => (hmax t ht hg').2.2 h)

#print axioms actual_flags_from_cleared_chart
#print axioms polynomial_arc_rank_at_least
#print axioms rank_open_of_cleared_arc
end
end RectangularH3.Projective
