import ResearchVerification.Friedland.CompactModularElimination

/-! An alternative exact rank certificate for a literal finite
integer minor. Rowwise verification of A[p,:]=L*U avoids reducing
the entire nested elimination trace in one kernel computation.
Neither the producer nor a claimed rank is trusted. -/

namespace ResearchVerification.Friedland.TriangularProductCertificate

open Matrix Module
open scoped BigOperators

/-- An arbitrary selected row map is enough: if the square selected
matrix is invertible, so is the original square matrix. -/
theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p : Fin n → Fin n) (L U : Matrix (Fin n) (Fin n) (ZMod 101))
    (h : (A.map (Int.castRingHom (ZMod 101))).submatrix p id=L*U)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hl : ∀ i,L i i ≠ 0) (hu : ∀ i,U i i ≠ 0) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  let M := A.map (Int.castRingHom (ZMod 101))
  have hdet : (M.submatrix p id).det ≠ 0 := by
    change ((A.map (Int.castRingHom (ZMod 101))).submatrix p id).det ≠ 0
    rw [h,Matrix.det_mul,Matrix.det_of_isLowerTriangular L hL,
      Matrix.det_of_isUpperTriangular hU]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hl i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hu i))
  have hr : (M.submatrix p id).rank=n := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hM : M.rank=n := by
    apply le_antisymm (by simpa only [Fintype.card_fin] using M.rank_le_card_width)
    calc
      n=(M.submatrix p id).rank := hr.symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M p id
  have hs : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change M.rank=Module.finrank (ZMod 101) (Fin n → ZMod 101)
    rw [hM,Module.finrank_pi,Fintype.card_fin]
  have hmod : M.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp hs))
  have hA : A.det ≠ 0 := by
    intro he
    apply hmod
    change (A.map (Int.castRingHom (ZMod 101))).det=0
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA

/-- Packed base-101 digits are only a compact input encoding.
Every equality involving them is checked in the proof. -/
def digit (rows : Array ℕ) (i j : ℕ) : ZMod 101 :=
  ((rows[i]?.getD 0/101^j)%101 : ℕ)

def lower {n : ℕ} (rows : Array ℕ) : Matrix (Fin n) (Fin n) (ZMod 101) :=
  fun i j => if i = j then 1 else if j < i then digit rows i.val j.val else 0

def upper {n : ℕ} (rows : Array ℕ) : Matrix (Fin n) (Fin n) (ZMod 101) :=
  fun i j => if i ≤ j then digit rows i.val j.val else 0

theorem lower_tri {n : ℕ} (rows : Array ℕ) : (lower (n:=n) rows).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [lower,ne_of_lt hij,not_lt_of_ge hij.le]

theorem upper_tri {n : ℕ} (rows : Array ℕ) : (upper (n:=n) rows).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [upper,not_le_of_gt hij]

theorem lower_diag {n : ℕ} (rows : Array ℕ) (i : Fin n) :
    lower rows i i ≠ 0 := by
  change (if i = i then (1 : ZMod 101) else if i < i then digit rows i.val i.val else 0) ≠ 0
  rw [if_pos rfl]
  decide

#print axioms complex_unit

end ResearchVerification.Friedland.TriangularProductCertificate
