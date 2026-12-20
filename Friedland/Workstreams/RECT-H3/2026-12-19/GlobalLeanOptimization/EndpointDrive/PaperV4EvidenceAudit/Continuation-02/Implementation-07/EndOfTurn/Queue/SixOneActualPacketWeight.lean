import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
noncomputable section

def actualPacketWeight {L : Type*} [DecidableEq L] {p : ℕ}
    (a : Fin (p+1) ↪ L) (j : L) : ℂ :=
  ∑ i : Fin (p+1), if a i = j then (if i = Fin.last p then -(p : ℂ) else 1) else 0

theorem actualPacketWeight_apply {L : Type*} [DecidableEq L] {p : ℕ}
    (a : Fin (p+1) ↪ L) (i : Fin (p+1)) :
    actualPacketWeight a (a i) = if i=Fin.last p then -(p : ℂ) else 1 := by
  classical
  unfold actualPacketWeight
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [a.injective.ne hj]
  · simp

theorem actualPacketWeight_sum_zero {L : Type*} [Fintype L] [DecidableEq L] {p : ℕ}
    (a : Fin (p+1) ↪ L) :
    ∑ j, actualPacketWeight a j = 0 := by
  classical
  unfold actualPacketWeight
  rw [Finset.sum_comm]
  have h (i : Fin (p+1)) :
      (∑ j : L, if a i = j then (if i=Fin.last p then -(p : ℂ) else 1) else 0) =
        if i=Fin.last p then -(p : ℂ) else 1 := by
    rw [Finset.sum_eq_single (a i)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  simp_rw [h]
  rw [Fin.sum_univ_castSucc]
  have hlast (i : Fin p) : i.castSucc ≠ Fin.last p := Fin.castSucc_ne_last i
  simp [hlast]

theorem actualPacketWeight_nonzero_on {L : Type*} [DecidableEq L] {p : ℕ}
    (a : Fin (p+1) ↪ L) (hp : 0<p) (i : Fin (p+1)) :
    actualPacketWeight a (a i) ≠ 0 := by
  rw [actualPacketWeight_apply]
  split
  · exact neg_ne_zero.mpr (by exact_mod_cast hp.ne')
  · exact one_ne_zero

theorem actualPacketWeight_zero_off {L : Type*} [DecidableEq L] {p : ℕ}
    (a : Fin (p+1) ↪ L) (j : L) (hj : j ∉ Set.range a) :
    actualPacketWeight a j = 0 := by
  unfold actualPacketWeight
  apply Finset.sum_eq_zero
  intro i _
  simp [show a i ≠ j from fun h => hj ⟨i,h⟩]
end
end RectangularH3.FirstAxes.SixOne
