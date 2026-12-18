import TwoTicketShared186
import SplitReadback158

namespace RectangularH3.SmallWide.Split186
open Matrix RectangularH3.SmallWide.RepChart153
open RectangularH3.Packet RectangularH3.SmallWide.Split153
open RectangularH3.SmallWide.Split158
noncomputable section

theorem rawFrame_killed {R K N D : Type*} [CommRing R]
    [Fintype K] [Fintype D] [Fintype N] [DecidableEq K] [DecidableEq D]
    (Z : Matrix K N R) (e : N ≃ K ⊕ D) :
    Z * rawKernelFrame Z e = 0 := by
  have hZ : Matrix.fromCols (pivotLeft Z e) (pivotRight Z e) = Z.submatrix id e.symm := by
    ext i j
    cases j <;> rfl
  unfold rawKernelFrame
  calc
    Z * (pivotKernel (pivotLeft Z e) (pivotRight Z e)).submatrix e id =
      (Z.submatrix id e.symm) * pivotKernel (pivotLeft Z e) (pivotRight Z e) := by
        ext i j
        change (∑ n, Z i n * pivotKernel (pivotLeft Z e) (pivotRight Z e) (e n) j) =
          ∑ w : K ⊕ D, Z i (e.symm w) * pivotKernel (pivotLeft Z e) (pivotRight Z e) w j
        rw [← e.sum_comp]
        simp only [e.symm_apply_apply]
    _ = 0 := by rw [← hZ, pivotKernel_killed]

def TicketChart.coeff {R : Type*} [CommRing R] {r b k : ℕ}
    (C : TicketChart r b k) (Y : Matrix (Fin r) (Fin b) R) : Matrix (Fin C.n) (Fin k) R :=
  let S := rawKernelFrame (Y.submatrix C.succ id) C.es
  let W := rawKernelFrame (Y.submatrix C.owner id * S)ᵀ C.ed
  W * rawKernelFrame (W.submatrix C.earlier id) C.et

theorem TicketChart.coeff_killed {R : Type*} [CommRing R] {r b k : ℕ}
    (C : TicketChart r b k) (Y : Matrix (Fin r) (Fin b) R) :
    (Y.submatrix C.owner id * rawKernelFrame (Y.submatrix C.succ id) C.es)ᵀ * C.coeff Y = 0 := by
  unfold TicketChart.coeff
  dsimp only
  rw [← Matrix.mul_assoc, rawFrame_killed, Matrix.zero_mul]

theorem TicketChart.coeff_early_zero {R : Type*} [CommRing R] {r b k : ℕ}
    (C : TicketChart r b k) (Y : Matrix (Fin r) (Fin b) R)
    (i : Fin C.e) (j : Fin k) : C.coeff Y (C.earlier i) j = 0 := by
  let S := rawKernelFrame (Y.submatrix C.succ id) C.es
  let W := rawKernelFrame (Y.submatrix C.owner id * S)ᵀ C.ed
  let T := rawKernelFrame (W.submatrix C.earlier id) C.et
  have hz : (W.submatrix C.earlier id) * T = 0 := rawFrame_killed _ _
  exact congrFun (congrFun hz i) j

theorem TicketChart.eval_row {R : Type*} [CommRing R] {r b k : ℕ}
    (C : TicketChart r b k) (Y : Matrix (Fin r) (Fin b) R)
    (i : Fin k) (j : Fin b) :
    C.eval Y i j = ∑ l : Fin C.t, C.coeff Y (C.core l) i * Y (C.owner (C.core l)) j := rfl

#print axioms rawFrame_killed
#print axioms TicketChart.coeff_killed
#print axioms TicketChart.coeff_early_zero
#print axioms TicketChart.eval_row
end
end RectangularH3.SmallWide.Split186
