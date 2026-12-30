import FBIntegerAugmentation
import Mathlib.Tactic.Abel

/- Actual receiver quotient and enlargement to the whole physical correction
   family. These are the exact generic algebra needed after common-open
   transfer of the individual fixed pair certificates. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K N U D P E H HS : Type*} [Field K]
variable [Fintype N] [Fintype U] [Fintype D] [Fintype P] [Fintype H]

/-- After the actual ambient augmented interpolation is onto, project it
    through ANY genuine receiver quotient killing the true radial rows.
    The chosen modular conormal basis from the witness need not persist at
    the common tuple. -/
theorem augmented_to_actual_receiver_quotient
    (A : Matrix N U K) (B : Matrix P D K) (C : H→Matrix N D K)
    (F : Matrix E D K) (radialZero : B*F.transpose=0)
    (ontoF : Function.Surjective F.mulVec)
    (augmented : ∀ R : Matrix N D K, ∃ X : Matrix U D K,
      ∃ Y : Matrix N P K, ∃ l : H→K,A*X+Y*B+(∑ i,l i•C i)=R)
    (R : Matrix N E K) : ∃ X : Matrix U E K, ∃ l : H→K,
      A*X+(∑ i,l i•(C i*F.transpose))=R := by
  classical
  choose v hv using fun n : N => ontoF (fun e => R n e)
  let R0 : Matrix N D K := fun n d => v n d
  have hR0 : R0*F.transpose=R := by
    ext n e
    have h := congrFun (hv n) e
    simpa only [R0,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,mul_comm] using h
  obtain ⟨X,Y,l,h⟩ := augmented R0
  have hS : (∑ i,l i•C i)*F.transpose=∑ i,l i•(C i*F.transpose) := by
    let s : Finset H := Finset.univ
    change (∑ i ∈ s,l i•C i)*F.transpose=∑ i ∈ s,l i•(C i*F.transpose)
    clear_value s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Matrix.add_mul,Matrix.smul_mul,ih]
  refine ⟨X*F.transpose,l,?_⟩
  have q := congrArg (fun M : Matrix N D K => M*F.transpose) h
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,radialZero,
    Matrix.mul_zero,add_zero,hS,hR0] at q
  exact q

section Enlargement
variable [Fintype HS] [DecidableEq H]

/-- The selected rows are allowed physical operations of the full family.
    Extending scalars by summing on their actual labels preserves the formula.
    Even a repeated label introduces no phantom independent direction. -/
theorem augmented_enlarge_corrections
    (A : Matrix N U K) (B : Matrix P D K) (C : H→Matrix N D K)
    (f : HS→H) (small : ∀ R : Matrix N D K, ∃ X : Matrix U D K,
      ∃ Y : Matrix N P K, ∃ l : HS→K,A*X+Y*B+(∑ i,l i•C (f i))=R) :
    ∀ R : Matrix N D K, ∃ X : Matrix U D K,
      ∃ Y : Matrix N P K, ∃ l : H→K,A*X+Y*B+(∑ i,l i•C i)=R := by
  classical
  intro R
  obtain ⟨X,Y,l,h⟩ := small R
  let v : H→K := ∑ j : HS, Pi.single (f j) (l j)
  refine ⟨X,Y,v,?_⟩
  have e : (∑ i : H,v i•C i) = (∑ j : HS,l j•C (f j)) := by
    dsimp only [v]
    simp only [Finset.sum_apply,Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  rw [e,h]

end Enlargement

#print axioms augmented_to_actual_receiver_quotient
#print axioms augmented_enlarge_corrections
end RectangularH3.FBOriginalV24
