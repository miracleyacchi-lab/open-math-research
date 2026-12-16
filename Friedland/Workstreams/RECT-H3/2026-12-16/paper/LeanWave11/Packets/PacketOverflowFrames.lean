import PacketOverflowMoving

/-! Determinant-scaled quotient/slot extraction from moving full frames.
Rows may be selected from these quotient and extractor coordinates
independently, on the same determinant-open raw-factor locus. -/
namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {V I : Type*} [Fintype I] [DecidableEq I]

def numerator (B : Matrix I I (MvPolynomial V ℂ)) (p : I → MvPolynomial V ℂ) :
    I → MvPolynomial V ℂ := B.adjugate.mulVec p

theorem eval_numerator (B : Matrix I I (MvPolynomial V ℂ)) (z : I → MvPolynomial V ℂ)
    (w : V → ℂ) :
    (fun i => eval w (numerator B z i)) =
      (B.map (eval w)).adjugate.mulVec (fun i => eval w (z i)) := by
  have he := (eval w).map_adjugate B
  simp only [RingHom.mapMatrix_apply] at he
  funext i
  conv_rhs => rw [← he]
  simp [numerator,Matrix.mulVec_apply_eq_sum,map_sum,Matrix.map_apply]

theorem coord_on_frame (B : Matrix I I ℂ) (z : I → ℂ) :
    B.adjugate.mulVec (B.mulVec z) = B.det • z := by
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem coord_normalized (B : Matrix I I ℂ) (h : B.det ≠ 0) (z : I → ℂ) :
    B.det⁻¹ • B.adjugate.mulVec (B.mulVec z) = z := by
  rw [coord_on_frame,inv_smul_smul₀ h]

theorem coord_surjective (B : Matrix I I ℂ) (h : B.det ≠ 0) :
    Function.Surjective (fun z => B.det⁻¹ • B.adjugate.mulVec z) :=
  fun z => ⟨B.mulVec z,coord_normalized B h z⟩

theorem raw_coord_on_frame (B : Matrix I I (MvPolynomial V ℂ)) (z : I → ℂ)
    (p : V → ℂ) (h : eval p B.det ≠ 0) :
    (eval p B.det)⁻¹ •
      (B.map (eval p)).adjugate.mulVec ((B.map (eval p)).mulVec z) = z := by
  have he : (B.map (eval p)).det = eval p B.det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  rw [← he]
  exact coord_normalized _ (he.symm ▸ h) z

def projection {K : Type*} (e : K ↪ I) (B : Matrix I I (MvPolynomial V ℂ)) :
    Matrix K I (MvPolynomial V ℂ) :=
  fun i j => B.adjugate (e i) j

theorem projection_surjective {K : Type*} (e : K ↪ I)
    (B : Matrix I I (MvPolynomial V ℂ)) (w : V → ℂ) (h : eval w B.det ≠ 0) :
    Function.Surjective ((projection e B).map (eval w) |>.map
      (fun z => z / eval w B.det)).mulVec := by
  classical
  let T := B.map (eval w)
  have hT : T.det = eval w B.det := by
    unfold T
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  have ht := (eval w).map_adjugate B
  simp only [RingHom.mapMatrix_apply] at ht
  intro q
  let z : I → ℂ := Function.extend e q (fun _ => 0)
  refine ⟨T.mulVec z,?_⟩
  have hx := coord_normalized T (hT.symm ▸ h) z
  funext i
  calc
    _ = (T.det⁻¹ • T.adjugate.mulVec (T.mulVec z)) (e i) := by
      rw [Pi.smul_apply,smul_eq_mul]
      simp only [Matrix.mulVec_apply_eq_sum,Finset.mul_sum,Matrix.map_apply,projection,hT,div_eq_mul_inv]
      apply Finset.sum_congr rfl
      intro j _
      have h' := congrFun (congrFun ht (e i)) j
      simp only [Matrix.map_apply] at h'
      rw [h']
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = z (e i) := congrFun hx (e i)
    _ = q i := e.injective.extend_apply q _ i

#print axioms eval_numerator
#print axioms raw_coord_on_frame
#print axioms projection_surjective
end
end RectangularH3.Packet.Overflow
