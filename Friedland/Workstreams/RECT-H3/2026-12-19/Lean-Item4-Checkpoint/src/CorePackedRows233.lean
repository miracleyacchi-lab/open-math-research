import CoreFanPackedMinor200

/-! Row-packed readback for large local rank certificates. Each objective
entry still uses a literal equality of the original reduced matrix. The
inverse reads one packed row and one packed column, not a megabit word. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix RectangularH3.SmallWide.Split188

structure CorePackedRows233 where
  data : List ℕ

def CorePackedRows233.digit (A : CorePackedRows233) (i j : ℕ) : ℕ :=
  (A.data.getD i 0 >>> (10*j)) % 1024

def CorePackedRows233.matrix {m n : ℕ} (A : CorePackedRows233) :
    Matrix (Fin m) (Fin n) (ZMod 1009) :=
  fun i j => A.digit i.val j.val

def corePackedRowsDot233 (k : ℕ) (A B : CorePackedRows233) (i j : ℕ) : ℕ :=
  dotNat k (fun l => A.digit i l.val * B.digit j l.val) % 1009

theorem core_packed_rows_inverse233 {m : ℕ} (A V : CorePackedRows233)
    (h : ∀ i j : Fin m, corePackedRowsDot233 m A V i.val j.val = if i=j then 1 else 0) :
    (A.matrix : Matrix (Fin m) (Fin m) (ZMod 1009)) * V.matrixᵀ = 1 := by
  ext i j
  have hh := congrArg (fun n : ℕ => (n : ZMod 1009)) (h i j)
  simp only [corePackedRowsDot233,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul] at hh
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases e : i=j <;> simpa [CorePackedRows233.matrix,e] using hh

/-- Rectangular selection and reordering are unchanged from the proven
small-packet method. The only change is storage/readback of the numbers. -/
theorem core_packed_rows_inj233 {I N : Type*} [Fintype N]
    {m : ℕ} (A : Matrix I N (ZMod 1009)) (pick : Fin m → I) (col : Fin m ≃ N)
    (Pcol B : CorePackedRows233)
    (readback : A.submatrix pick col = Pcol.matrixᵀ)
    (verify : ∀ i j : Fin m, corePackedRowsDot233 m B Pcol i.val j.val=if i=j then 1 else 0) :
    Function.Injective A.mulVec := by
  have hB : B.matrix * A.submatrix pick col = 1 := by
    rw [readback]
    exact core_packed_rows_inverse233 B Pcol verify
  intro u v eq
  have e (z : N → ZMod 1009) :
      (A.submatrix pick col).mulVec (z ∘ col) = A.mulVec z ∘ pick := by
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_def,Equiv.apply_symm_apply]
  have hv := congrArg (fun w => (B.matrix : Matrix (Fin m) (Fin m) (ZMod 1009)).mulVec (w ∘ pick)) eq
  rw [←e u,←e v,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hB,
      Matrix.one_mulVec,Matrix.one_mulVec] at hv
  funext j
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun hv (col.symm j)

#print axioms core_packed_rows_inverse233
#print axioms core_packed_rows_inj233
end RectangularH3.FortyEight.SmallWide
