import SharedSpineRankPencil
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots

namespace RectangularH3.SharedSpine
open Matrix Polynomial

/-- Actual bordered minors of one fixed row/column split are identically
zero if the original evaluated polynomial matrix has rank at most the
pivot size on any infinite parameter set. No regularity at exceptional
values of the parameter is assumed. -/
theorem bordered_minors_zero_of_infinite_rank_bound
    {I J p u q : Type*} [Fintype J] [Fintype p] [DecidableEq p]
    (A : Matrix I J ℂ[X]) (er : p ⊕ u ≃ I) (ec : p ⊕ q ≃ J)
    (B : Matrix p p ℂ[X]) (C : Matrix p q ℂ[X])
    (D : Matrix u p ℂ[X]) (E : Matrix u q ℂ[X])
    (hblock : A.submatrix er ec = Matrix.fromBlocks B C D E)
    (S : Set ℂ) (hS : S.Infinite)
    (hRank : ∀ t ∈ S, (A.map (Polynomial.evalRingHom t)).rank ≤ Fintype.card p) :
    ∀ i j, (Matrix.fromBlocks B
      (fun k (_ : Unit) => C k j)
      (fun (_ : Unit) k => D i k) (fun (_ _ : Unit) => E i j)).det = 0 := by
  classical
  intro i j
  let ir : p ⊕ Unit → I := fun s => er (Sum.elim Sum.inl (fun _ => Sum.inr i) s)
  let ic : p ⊕ Unit → J := fun s => ec (Sum.elim Sum.inl (fun _ => Sum.inr j) s)
  let L := A.submatrix ir ic
  have hL : L = Matrix.fromBlocks B
      (fun k (_ : Unit) => C k j)
      (fun (_ : Unit) k => D i k) (fun (_ _ : Unit) => E i j) := by
    apply Matrix.ext
    intro x y
    cases x <;> cases y <;> exact congrFun (congrFun hblock _) _
  rw [← hL]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply hS.mono
  intro t ht
  change L.det.eval t = 0
  rw [show L.det.eval t = (L.map (Polynomial.evalRingHom t)).det from
    (Polynomial.evalRingHom t).map_det L]
  by_contra! hz
  have hr := Matrix.rank_of_det_ne_zero hz
  have hb := (Matrix.rank_submatrix_le (A.map (Polynomial.evalRingHom t)) ir ic).trans (hRank t ht)
  change (L.map (Polynomial.evalRingHom t)).rank ≤ Fintype.card p at hb
  rw [hr, Fintype.card_sum, Fintype.card_unit] at hb
  omega

#print axioms bordered_minors_zero_of_infinite_rank_bound
end RectangularH3.SharedSpine
