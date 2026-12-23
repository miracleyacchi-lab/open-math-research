import Mathlib.Data.Complex.Basic
import SharedSpineActualMatrixCoordinatePivot
import SharedSpinePolynomialRankExtend
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Polynomial

/-- The actual coefficient pencil is maximal on an infinite subset;
exceptions are exactly avoided by one actual nonzero pivot polynomial. -/
theorem paper_linear_pencil_rank_open1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A B : V→ₗ[ℂ] W)
    (hMax : ∀ t : ℂ, finrank ℂ (LinearMap.range (A+t • B))≤finrank ℂ (LinearMap.range A)) :
    ∃ S : Set ℂ, S.Infinite ∧ ∀ t∈S,
      finrank ℂ (LinearMap.range (A+t • B))=finrank ℂ (LinearMap.range A) := by
  classical
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let A' := A.toMatrix b c
  let B' := B.toMatrix b c
  let Q : Matrix (Fin (finrank ℂ W)) (Fin (finrank ℂ V)) ℂ[X] :=
    fun i j=>C (A' i j)+X*C (B' i j)
  have hQ (t : ℂ) : Q.map (Polynomial.evalRingHom t)=(A+t • B).toMatrix b c := by
    ext i j
    change (C (A' i j)+X*C (B' i j)).eval t=_
    have hh : (A+t • B).toMatrix b c=A'+t • B' := by simp [A',B']
    rw [hh]
    change (C (A' i j)+X*C (B' i j)).eval t=A' i j+t*B' i j
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have hQ0 : Q.map (Polynomial.evalRingHom 0)=A' := by simpa [A'] using hQ 0
  obtain ⟨I',J',hJ',er,ec,hPivot⟩ :=
    RectangularH3.SharedSpine.Literal.actual_matrix_rank_coordinate_pivot A' A'.rank rfl
  let N := Q.submatrix (fun i=>er (.inl i)) (fun j=>ec (.inl j))
  have hdet (t : ℂ) : N.det.eval t =
      (((A+t • B).toMatrix b c).submatrix (fun i=>er (.inl i)) (fun j=>ec (.inl j))).det := by
    rw [show N.det.eval t=(N.map (Polynomial.evalRingHom t)).det from
      (Polynomial.evalRingHom t).map_det N]
    change ((Q.map (Polynomial.evalRingHom t)).submatrix _ _).det=_
    rw [hQ]
  have hn : N.det≠0 := by
    intro h
    have he := hdet 0
    rw [h,Polynomial.eval_zero] at he
    apply hPivot
    simpa [A'] using he.symm
  let S : Set ℂ := {t | Polynomial.IsRoot N.det t}ᶜ
  refine ⟨S,(Polynomial.finite_setOfPred_isRoot hn).infinite_compl,?_⟩
  intro t ht
  have hd : N.det.eval t≠0 := ht
  rw [hdet] at hd
  have hm := Matrix.rank_of_det_ne_zero hd
  have hle := Matrix.rank_submatrix_le ((A+t • B).toMatrix b c)
    (fun i=>er (.inl i)) (fun j=>ec (.inl j))
  rw [hm,Fintype.card_fin, Matrix.rank_eq_finrank_range_toLin _ c b,Matrix.toLin_toMatrix] at hle
  rw [Matrix.rank_eq_finrank_range_toLin _ c b,Matrix.toLin_toMatrix] at hle
  exact le_antisymm (hMax t) hle

/-- All probes of a polynomial linear-map curve suffice to extend
the actual rank bound from infinitely many regular parameters. -/
theorem paper_linear_rank_bound_from_probes1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (curve : ℂ → V→ₗ[ℂ] W)
    (hpoly : ∀ (v : V) (l : Dual ℂ W), ∃ q : ℂ[X], ∀ t,q.eval t=l (curve t v))
    (p : ℕ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ t∈S, finrank ℂ (LinearMap.range (curve t))≤p) :
    ∀ t,finrank ℂ (LinearMap.range (curve t))≤p := by
  classical
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  choose Q hQ using hpoly
  let N : Matrix (Fin (finrank ℂ W)) (Fin (finrank ℂ V)) ℂ[X] :=
    fun i j=>Q (b j) (c.coord i)
  have hN (t : ℂ) : N.map (Polynomial.evalRingHom t)=(curve t).toMatrix b c := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply]
    exact hQ (b j) (c.coord i) t
  have hR (t : ℂ) : (N.map (Polynomial.evalRingHom t)).rank=
      finrank ℂ (LinearMap.range (curve t)) := by
    rw [hN,Matrix.rank_eq_finrank_range_toLin _ c b,Matrix.toLin_toMatrix]
  have hall := RectangularH3.SharedSpine.polynomial_matrix_rank_bound_of_infinite N p S hS
    (fun t ht=>by rw [hR]; exact h t ht)
  intro t
  rw [←hR]
  exact hall t

#print axioms paper_linear_pencil_rank_open1405
#print axioms paper_linear_rank_bound_from_probes1405
end RectangularH3.PaperPencil
