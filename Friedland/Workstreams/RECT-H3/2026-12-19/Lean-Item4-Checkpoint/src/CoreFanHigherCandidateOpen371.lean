import CoreFanHigherJointCore365
import ContactColumns
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Rank gates on the unconstrained marked matrices. The augmented
matrix avoids a quotient or a chosen kernel: it records x_i=0 as an
extra output of the same donor+h-th stack. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

def higherDonorStack371 {R Q : Type} {m V : ℕ}
    (M : HigherMarked365 m → Matrix Q (Fin V) R) : Matrix Q (Fin m × Fin V) R :=
  fun q ij => M (.some (.some ij.1)) q ij.2

def higherFromCols371 {R Q : Type} {m V : ℕ}
    (M : HigherMarked365 m → Matrix Q (Fin V) R) (j : HigherMarked365 m) :
    Matrix Q ((Fin m × Fin V) ⊕ Fin V) R :=
  Matrix.fromCols (higherDonorStack371 M) (M j)

def higherSelect371 {R : Type} [Zero R] [One R] {m V : ℕ} (i : Fin m) :
    Matrix (Fin V) ((Fin m × Fin V) ⊕ Fin V) R :=
  Matrix.fromCols (fun j t => if t=(i,j) then 1 else 0) 0

def higherAugmented371 {R Q : Type} [Zero R] [One R] {m V : ℕ}
    (M : HigherMarked365 m → Matrix Q (Fin V) R) (i : Fin m) :
    Matrix (Q ⊕ Fin V) ((Fin m × Fin V) ⊕ Fin V) R :=
  Matrix.fromRows (higherFromCols371 M (.some none)) (higherSelect371 i)

def HigherCandidateRanks371 {Q : Type} {m V : ℕ}
    (M : HigherMarked365 m → Matrix Q (Fin V) ℂ) : Prop :=
  Function.Injective (higherDonorStack371 M).mulVec ∧
  Function.Surjective (higherFromCols371 M (.some none)).mulVec ∧
  Function.Surjective (higherFromCols371 M none).mulVec ∧
  ∀ i, Function.Injective (higherAugmented371 M i).mulVec

def higherRawMarked371 {Q : Type} {m V : ℕ}
    (z : HigherMarked365 m × Q × Fin V → ℂ) : HigherMarked365 m → Matrix Q (Fin V) ℂ :=
  fun j a b => z (j,a,b)

theorem higherCandidate_generic371 {Q : Type} [Fintype Q] {m V : ℕ}
    (M : HigherMarked365 m → Matrix Q (Fin V) ℂ) (hM : HigherCandidateRanks371 M) :
    Contact.Generic (fun z : HigherMarked365 m × Q × Fin V → ℂ => HigherCandidateRanks371 (higherRawMarked371 z)) := by
  classical
  let σ := HigherMarked365 m × Q × Fin V
  let N (j : HigherMarked365 m) : Matrix Q (Fin V) (MvPolynomial σ ℂ) := fun a b => X (j,a,b)
  let z₀ : σ → ℂ := fun j => M j.1 j.2.1 j.2.2
  have h0 : higherRawMarked371 z₀=M := rfl
  have hA (z : σ → ℂ) : (higherDonorStack371 N).map (eval z) =
      higherDonorStack371 (higherRawMarked371 z) := by
    apply Matrix.ext
    intro i j
    exact eval_X _
  have hB (z : σ → ℂ) (j : HigherMarked365 m) :
      (higherFromCols371 N j).map (eval z) =
        higherFromCols371 (higherRawMarked371 z) j := by
    apply Matrix.ext
    intro a j'
    rcases j' with ij|b
    · exact eval_X _
    · exact eval_X _
  have hC (z : σ → ℂ) (i : Fin m) : (higherAugmented371 N i).map (eval z) =
      higherAugmented371 (higherRawMarked371 z) i := by
    apply Matrix.ext
    intro a j
    rcases a with a|a
    · exact congrFun (congrFun (hB z (.some none)) a) j
    · rcases j with t|j
      · change eval z (if t=(i,a) then 1 else 0) = if t=(i,a) then 1 else 0
        split_ifs <;> simp
      · exact map_zero (eval z)
  have ha : Contact.Generic (fun z : σ → ℂ => Function.Injective (higherDonorStack371 (higherRawMarked371 z)).mulVec) := by
    have hseed : Function.Injective ((higherDonorStack371 N).map (eval z₀)).mulVec := by
      rw [hA,h0]
      exact hM.1
    exact (Contact.generic_injective (higherDonorStack371 N) ⟨z₀,hseed⟩).mono
      (fun z hz => by rw [←hA]; exact hz)
  have hb (j : HigherMarked365 m) (hj : Function.Surjective (higherFromCols371 M j).mulVec) :
      Contact.Generic (fun z : σ → ℂ => Function.Surjective (higherFromCols371 (higherRawMarked371 z) j).mulVec) := by
    have hseed : Function.Surjective ((higherFromCols371 N j).map (eval z₀)).mulVec := by
      rw [hB,h0]
      exact hj
    exact (Contact.generic_surjective (higherFromCols371 N j) ⟨z₀,hseed⟩).mono
      (fun z hz => by rw [←hB]; exact hz)
  have hc (i : Fin m) : Contact.Generic
      (fun z : σ → ℂ => Function.Injective (higherAugmented371 (higherRawMarked371 z) i).mulVec) := by
    have hseed : Function.Injective ((higherAugmented371 N i).map (eval z₀)).mulVec := by
      rw [hC,h0]
      exact hM.2.2.2 i
    exact (Contact.generic_injective (higherAugmented371 N i) ⟨z₀,hseed⟩).mono
      (fun z hz => by rw [←hC]; exact hz)
  exact ha.and ((hb (.some none) hM.2.1).and ((hb none hM.2.2.1).and (Contact.generic_forall hc)))

#print axioms higherCandidate_generic371
end
end RectangularH3.FortyEight.SmallWide
