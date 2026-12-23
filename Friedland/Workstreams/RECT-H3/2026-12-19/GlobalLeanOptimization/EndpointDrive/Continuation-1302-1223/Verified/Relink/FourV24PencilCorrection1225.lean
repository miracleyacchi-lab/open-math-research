import Target
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

variable {K L : Type*} [CommRing K] [CommRing L] {b k : ℕ}

def seatVec1225 (e : Fin k↪Fin b) (z : Fin k→K) : Fin b→K :=
  fun j=>∑ i,if e i=j then z i else 0

theorem mulVec_seat1225 (P : Matrix (Fin k) (Fin b) K) (e : Fin k↪Fin b)
    (z : Fin k→K) : P *ᵥ seatVec1225 e z = P.submatrix id e *ᵥ z := by
  classical
  funext i
  simp only [Matrix.mulVec,dotProduct,seatVec1225,Finset.mul_sum,Matrix.submatrix_apply,id_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single (e u)]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj),mul_zero]
  · simp

/-- Polynomial Cramer correction for one fixed pencil mark.
P*ᵥz=0 at the base point implies the new native vector is det(A) times
the old one; for every P it is an actual kernel vector. -/
def pencilCorrection1225 (P : Matrix (Fin k) (Fin b) K)
    (e : Fin k↪Fin b) (z : Fin b→K) : Fin b→K :=
  let A := P.submatrix id e
  A.det • z - seatVec1225 e (A.adjugate *ᵥ (P *ᵥ z))

theorem pencilCorrection_kernel1225 (P : Matrix (Fin k) (Fin b) K)
    (e : Fin k↪Fin b) (z : Fin b→K) :
    P *ᵥ pencilCorrection1225 P e z=0 := by
  unfold pencilCorrection1225
  dsimp only
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,mulVec_seat1225,Matrix.mulVec_mulVec,
    Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]

theorem pencilCorrection_fixed1225 (P : Matrix (Fin k) (Fin b) K)
    (e : Fin k↪Fin b) (z : Fin b→K) (hz : P *ᵥ z=0) :
    pencilCorrection1225 P e z=(P.submatrix id e).det • z := by
  unfold pencilCorrection1225
  dsimp only
  rw [hz,Matrix.mulVec_zero]
  have h : seatVec1225 e (0 : Fin k→K)=0 := by funext j; simp [seatVec1225]
  rw [h,sub_zero]

theorem pencilCorrection_map1225 (f : K→+*L) (P : Matrix (Fin k) (Fin b) K)
    (e : Fin k↪Fin b) (z : Fin b→K) :
    (fun j=>f (pencilCorrection1225 P e z j))=
      pencilCorrection1225 (P.map f) e (fun j=>f (z j)) := by
  classical
  have hP : (P.submatrix id e).map f=(P.map f).submatrix id e := rfl
  have hdet : f (P.submatrix id e).det=((P.map f).submatrix id e).det := by
    rw [← hP]
    exact RingHom.map_det f _
  have hadj : (P.submatrix id e).adjugate.map f=((P.map f).submatrix id e).adjugate := by
    rw [← hP]
    exact RingHom.map_adjugate f _
  funext j
  simp only [pencilCorrection1225,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,hdet]
  congr 1
  simp only [seatVec1225,map_sum,apply_ite,map_zero]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hv : f ∘ (P *ᵥ z)=P.map f *ᵥ (f ∘ z) := by
    funext u
    exact RingHom.map_mulVec f P z u
  rw [RingHom.map_mulVec,hadj]
  exact congrArg (fun v => (((P.map f).submatrix id e).adjugate *ᵥ v) i) hv

#print axioms pencilCorrection_kernel1225
#print axioms pencilCorrection_fixed1225
#print axioms pencilCorrection_map1225
end
end RectangularH3.Four.V24
