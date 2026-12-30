import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- A local pair solve uses a selected subfamily of actual direction labels.
   Transfer every selected coefficient to its actual global label, summing
   repeated occurrences. This is not a linear independence assumption. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
variable {K D H O E U V : Type*} [CommRing K] [Fintype D] [Fintype H] [DecidableEq D]

theorem local_label_pushforward (labels:H→D) (l:H→K)
    (C:D→O→E→K) :
    ∃ v:D→K,∀ o e,(∑ d:D,v d*C d o e)=∑ h:H,l h*C (labels h) o e := by
  classical
  let v:D→K:=fun d=>∑ h:H,if labels h=d then l h else 0
  refine ⟨v,?_⟩
  intro o e
  simp only [v,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (labels h)]
  · simp
  · intro d _ ne
    simp [Ne.symm ne]
  · simp

/-- Exact restriction of the pushed-forward physical family to one actual
    pair of source and receiver index embeddings. Local row formula need
    hold only on those actual ranges, not on unrelated blocks. -/
theorem local_label_pair_extend (src:U↪O) (dst:V↪E) (labels:H→D)
    (C:D→O→E→K) (Local:H→U→V→K) (R:U→V→K)
    (read:∀ h i j,Local h i j=C (labels h) (src i) (dst j))
    (witness:∃l:H→K,∀ i j,(∑h:H,l h*Local h i j)=R i j) :
    ∃v:D→K,∀ i j,(∑d:D,v d*C d (src i) (dst j))=R i j := by
  obtain ⟨l,hl⟩:=witness
  obtain ⟨v,hv⟩:=local_label_pushforward labels l C
  refine ⟨v,?_⟩
  intro i j
  rw [hv]
  simp_rw [←read]
  exact hl i j

#print axioms local_label_pushforward
#print axioms local_label_pair_extend
end RectangularH3.FBOriginalV24
