import ResearchVerification.Friedland.RectH3.CertificateBridge

/-! Prime-parametric version of CompactModularElimination (fixed p=101).
The original is retained unchanged. Only integer row operations are replayed;
a nonzero diagonal triangular result certifies the actual selected minor. -/

namespace ResearchVerification.Friedland.RectH3.PrimeTrace

open Matrix
open scoped BigOperators

abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

def entry {n : ℕ} (A : Table n) (i j : Fin n) : ℤ :=
  A[i.val][j.val]

def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Table n :=
  Vector.ofFn (fun i => Vector.ofFn (A i))

def asMod (modulus : ℕ) {n : ℕ} (A : Table n) : Matrix (Fin n) (Fin n) (ZMod modulus) :=
  fun i j => entry A i j

theorem asMod_ofMatrix (modulus : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    asMod modulus (ofMatrix A) = A.map (Int.castRingHom (ZMod modulus)) := by
  ext i j
  simp [asMod,ofMatrix,entry,Matrix.map_apply]

/-- A row swap need not be recorded as a dense permutation matrix. -/
def swapRows {n : ℕ} (A : Table n) (k p : Fin n) : Table n :=
  Vector.ofFn (fun i => A[(Equiv.swap k p i).val])

theorem swap_entry {n : ℕ} (A : Table n) (k p i j : Fin n) :
    entry (swapRows A k p) i j=entry A (Equiv.swap k p i) j := by
  simp [swapRows,entry]

/-- Clear the pivot column below the diagonal using only integer
multiplication, subtraction and remainder. Rows whose entry already
vanishes are not modified. -/
def clearBelow (modulus : ℕ) {n : ℕ} (A : Table n) (k : Fin n) : Table n :=
  Vector.ofFn fun i =>
    if k < i ∧ entry A i k % modulus ≠ 0 then
      Vector.ofFn fun j =>
        (entry A k k*entry A i j-entry A i k*entry A k j)%modulus
    else A[i.val]

theorem clear_entry (modulus : ℕ) {n : ℕ} (A : Table n) (k i j : Fin n) :
    entry (clearBelow modulus A k) i j =
      if k < i ∧ entry A i k % modulus ≠ 0 then
        (entry A k k*entry A i j-entry A i k*entry A k j)%modulus
      else entry A i j := by
  have hrow : (clearBelow modulus A k)[i.val] =
      (if k < i ∧ entry A i k % modulus ≠ 0 then
        Vector.ofFn (fun j : Fin n =>
          (entry A k k*entry A i j-entry A i k*entry A k j)%modulus)
      else A[i.val]) := by
    unfold clearBelow
    rw [Vector.getElem_ofFn]
  by_cases h : k < i ∧ entry A i k % modulus ≠ 0
  · rw [if_pos h] at hrow
    rw [if_pos h]
    have H := congrArg (fun row : Vector ℤ n => row[j.val]) hrow
    simpa only [entry,Vector.getElem_ofFn] using H
  · rw [if_neg h] at hrow
    rw [if_neg h]
    exact congrArg (fun row : Vector ℤ n => row[j.val]) hrow

def step (modulus : ℕ) {n : ℕ} (A : Table n) (kp : Fin n × Fin n) : Table n :=
  clearBelow modulus (swapRows A kp.1 kp.2) kp.1

def replay (modulus : ℕ) {n : ℕ} (A : Table n) : List (Fin n × Fin n) → Table n
  | [] => A
  | kp::rest => replay modulus (step modulus A kp) rest

/-- Every elimination row is a linear combination of the original
rows. This holds even for malformed traces or zero pivots. -/
theorem swap_kernel (modulus : ℕ) {n : ℕ} (A : Table n) (k p : Fin n)
    (v : Fin n → ZMod modulus) (hv : (asMod modulus A).mulVec v=0) :
    (asMod modulus (swapRows A k p)).mulVec v=0 := by
  funext i
  have H := congrFun hv (Equiv.swap k p i)
  simpa only [Matrix.mulVec,dotProduct,asMod,swap_entry,Pi.zero_apply] using H

theorem clear_kernel (modulus : ℕ) {n : ℕ} (A : Table n) (k : Fin n)
    (v : Fin n → ZMod modulus) (hv : (asMod modulus A).mulVec v=0) :
    (asMod modulus (clearBelow modulus A k)).mulVec v=0 := by
  funext i
  by_cases h : k < i ∧ entry A i k % modulus ≠ 0
  · have hi : (∑ j,(entry A i j : ZMod modulus)*v j)=0 := congrFun hv i
    have hk : (∑ j,(entry A k j : ZMod modulus)*v j)=0 := congrFun hv k
    change (∑ j,(entry (clearBelow modulus A k) i j : ZMod modulus)*v j)=0
    have hcast (z : ℤ) : ((z % modulus : ℤ) : ZMod modulus) = (z : ZMod modulus) :=
      ZMod.intCast_mod z modulus
    simp only [clear_entry,if_pos h]
    simp_rw [hcast,Int.cast_sub,Int.cast_mul]
    calc
      _ = (entry A k k : ZMod modulus)*(∑ j,(entry A i j : ZMod modulus)*v j) -
          (entry A i k : ZMod modulus)*(∑ j,(entry A k j : ZMod modulus)*v j) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hi,hk,mul_zero,mul_zero,sub_zero]
  · have hi := congrFun hv i
    simpa only [Matrix.mulVec,dotProduct,asMod,clear_entry,if_neg h] using hi

theorem replay_kernel (modulus : ℕ) {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (v : Fin n → ZMod modulus) (hv : (asMod modulus A).mulVec v=0) :
    (asMod modulus (replay modulus A trace)).mulVec v=0 := by
  induction trace generalizing A with
  | nil => exact hv
  | cons kp rest ih =>
    exact ih (step modulus A kp) (clear_kernel modulus _ _ v (swap_kernel modulus A kp.1 kp.2 v hv))

/-- The checker accepts exactly a triangular output with nonzero
diagonal. It does not trust the trace producer. -/
def upperOK (modulus : ℕ) {n : ℕ} (A : Table n) : Bool :=
  (List.finRange n).all fun i =>
    decide ((entry A i i : ZMod modulus) ≠ 0) &&
      (List.finRange n).all fun j =>
        if j < i then decide ((entry A i j : ZMod modulus)=0) else true

def check (modulus : ℕ) {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n)) : Bool :=
  upperOK modulus (replay modulus A trace)

theorem upper_sound (modulus : ℕ) {n : ℕ} (A : Table n) (h : upperOK modulus A=true) :
    (asMod modulus A).IsUpperTriangular ∧ ∀ i,(asMod modulus A) i i ≠ 0 := by
  have hh (i : Fin n) :=
    List.all_eq_true.mp h i (List.mem_finRange i)
  constructor
  · intro i j hij
    change j < i at hij
    have H := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hh i)).2 j
      (List.mem_finRange j)
    simpa [asMod,hij] using H
  · intro i
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hh i)).1

theorem check_unit (modulus : ℕ) [Fact (Nat.Prime modulus)] {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (h : check modulus A trace=true) : IsUnit (asMod modulus A) := by

  obtain ⟨htri,hdiag⟩ := upper_sound modulus (replay modulus A trace) h
  have hu : IsUnit (asMod modulus (replay modulus A trace)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  have hk (v : Fin n → ZMod modulus) (hv : (asMod modulus A).mulVec v=0) : v=0 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [replay_kernel modulus A trace v hv,Matrix.mulVec_zero]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (asMod modulus A).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  ext v
  simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
  exact ⟨hk v,fun h => by rw [h,Matrix.mulVec_zero]⟩

/-- A verified trace on the literal integer minor proves the original
complex minor invertible, without an external computation axiom. -/
theorem complex_unit (modulus : ℕ) [Fact (Nat.Prime modulus)] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (trace : List (Fin n × Fin n)) (h : check modulus (ofMatrix A) trace=true) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by

  have hu := check_unit modulus (ofMatrix A) trace h
  rw [asMod_ofMatrix] at hu
  have hdet : (A.map (Int.castRingHom (ZMod modulus))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  exact complex_unit_of_mod_det modulus A hdet

/-- Apply a compact trace to an actual selected-column minor.
The selection is part of the finite certificate and must use
the original column matrix. -/
theorem selected_surjective (modulus : ℕ) [Fact (Nat.Prime modulus)] {n : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (A : Matrix (Fin n) U ℤ) (c : Fin n → U)
    (trace : List (Fin n × Fin n))
    (h : check modulus (ofMatrix (A.submatrix id c)) trace=true) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    (complex_unit modulus (A.submatrix id c) trace h)
  intro T
  obtain ⟨v,hv⟩ := hs T
  refine ⟨fun u => ∑ j : Fin n,if c j=u then v j else 0,?_⟩
  funext i
  rw [TensorBorderGlue.mulVec_column_extension]
  exact congrFun hv i

/-- Direct literal-factor certificate endpoint, valid at any prime. -/
theorem bounded_of_trace (modulus : ℕ) [Fact (Nat.Prime modulus)]
    {a b c r n : ℕ}
    (X : Fin r → Fin a → ℤ) (Y : Fin r → Fin b → ℤ) (Z : Fin r → Fin c → ℤ)
    (rows : Fin n ≃ Row a b c) (cols : Fin n → Col a b c r)
    (trace : List (Fin n × Fin n))
    (h : check modulus (ofMatrix ((integerTangent X Y Z).submatrix rows cols)) trace=true) :
    BoundedWitness a b c r :=
  bounded_of_actual_minor_unit X Y Z rows cols
    (complex_unit modulus _ trace h)

#print axioms check_unit
#print axioms complex_unit
#print axioms selected_surjective
#print axioms bounded_of_trace

end ResearchVerification.Friedland.RectH3.PrimeTrace

