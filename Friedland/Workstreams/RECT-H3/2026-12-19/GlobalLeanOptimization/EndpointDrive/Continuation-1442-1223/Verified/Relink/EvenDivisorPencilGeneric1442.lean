import EvenDivisorPencilAllSlope1442
import FourPencilBaseActual1302
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial
open RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

def evenPencilBlock1442 {K:Type*} {b k:ℕ}
    (P:Matrix (Fin k) (Fin 2×Fin b) K) (h:Fin 2) :
    Matrix (Fin k) (Fin b) K := fun i j=>P i (h,j)

theorem pencilCoeff_map1442 {K T:Type*} [CommRing K] [CommRing T]
    {k:ℕ} (f:K→+*T) (P Q:Matrix (Fin k) (Fin (k+1)) K) :
    (pencilCoeff1405 P Q).map f=pencilCoeff1405 (P.map f) (Q.map f) := by
  ext r s
  change f ((if r.1.val=s.1.val then P r.2 s.2 else 0)+
    (if r.1.val=s.1.val+1 then Q r.2 s.2 else 0)) =
    (if r.1.val=s.1.val then f (P r.2 s.2) else 0)+
    (if r.1.val=s.1.val+1 then f (Q r.2 s.2) else 0)
  split_ifs <;> simp

theorem evenMulVecSeat1442 {b k d:ℕ} (P:Matrix (Fin k) (Fin b) ℂ)
    (e:Fin d↪Fin b) (z:Fin d→ℂ) :
    P*ᵥseatVec1225 e z=P.submatrix id e*ᵥz := by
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

/-- Nonzero determinant of the coefficient action of the true subpencil
on the first k+1 second-factor coordinates gives one polynomial open
on the original quotient coordinate space. The entire infinite pencil
condition is supplied on that open. -/
theorem generic_all_slopes1442 {b k:ℕ} (hk:0<k) (hb:k<b) :
    Contact.Generic (fun z:PCoords1302 b k→ℂ=>
      Function.Surjective (evenPencilBlock1442 (rawP1302 z) 0).mulVec ∧
      ∀ c:ℂ, Function.Surjective
        (evenPencilBlock1442 (rawP1302 z) 1-c • evenPencilBlock1442 (rawP1302 z) 0).mulVec) := by
  classical
  let e:Fin (k+1)↪Fin b:=Fin.castLEEmb (by omega)
  let M:=pencilCoeff1405
    ((evenPencilBlock1442 (polyP1302 b k) 0).submatrix id e)
    ((evenPencilBlock1442 (polyP1302 b k) 1).submatrix id e)
  have hEval (z:PCoords1302 b k→ℂ) :
      M.map (eval z)=pencilCoeff1405
        ((evenPencilBlock1442 (rawP1302 z) 0).submatrix id e)
        ((evenPencilBlock1442 (rawP1302 z) 1).submatrix id e) := by
    unfold M
    rw [pencilCoeff_map1442]
    congr 1 <;> ext i j <;> simp [evenPencilBlock1442,polyP1302,rawP1302,Matrix.map_apply]
  let z0:PCoords1302 b k→ℂ:=fun p=>physicalP0_1302 b k p.1 p.2
  have hb0 : (evenPencilBlock1442 (rawP1302 z0) 0).submatrix id e=pencilShiftFirst1405 k := by
    ext i j
    simp [evenPencilBlock1442,rawP1302,z0,physicalP0_1302,pencilShiftFirst1405,e]
  have hb1 : (evenPencilBlock1442 (rawP1302 z0) 1).submatrix id e=pencilShiftSecond1405 k := by
    ext i j
    simp [evenPencilBlock1442,rawP1302,z0,physicalP0_1302,pencilShiftSecond1405,e]
    split_ifs <;> simp
  have hbS : Function.Surjective (M.map (eval z0)).mulVec := by
    rw [hEval,hb0,hb1]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Fintype.card_prod,Nat.mul_comm])).mp (pencilCoeff_base_injective1405 k)
  apply (Contact.generic_surjective M ⟨z0,hbS⟩).mono
  intro z hz
  rw [hEval] at hz
  let P:=evenPencilBlock1442 (rawP1302 z) 0
  let Q:=evenPencilBlock1442 (rawP1302 z) 1
  change Function.Surjective (pencilCoeff1405 (P.submatrix id e) (Q.submatrix id e)).mulVec at hz
  obtain ⟨hQ,hT⟩:=pencilCoeff_all_slope1442 hk _ _ hz
  have hP : Function.Surjective P.mulVec:=by
    intro y
    obtain ⟨x,hx⟩:=hT 0 y
    refine ⟨seatVec1225 e x,?_⟩
    rw [evenMulVecSeat1442]
    simpa using hx
  refine ⟨hP,?_⟩
  intro c
  by_cases hc:c=0
  · subst c
    intro y
    obtain ⟨x,hx⟩:=hQ y
    refine ⟨seatVec1225 e x,?_⟩
    change (Q-0 • P)*ᵥseatVec1225 e x=y
    simpa [evenMulVecSeat1442] using hx
  · intro y
    obtain ⟨x,hx⟩:=hT (-c)⁻¹ ((-c)⁻¹ • y)
    refine ⟨seatVec1225 e x,?_⟩
    change (Q-c • P)*ᵥseatVec1225 e x=y
    rw [evenMulVecSeat1442]
    have he : (Q-c • P).submatrix id e=
        (-c) • (P.submatrix id e+(-c)⁻¹ • Q.submatrix id e) := by
      ext i j
      simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,id_eq,Matrix.add_apply]
      field_simp
      ring
    rw [he,Matrix.smul_mulVec,hx,smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hc),one_smul]
#print axioms generic_all_slopes1442
end
end RectangularH3.EvenDivisor
