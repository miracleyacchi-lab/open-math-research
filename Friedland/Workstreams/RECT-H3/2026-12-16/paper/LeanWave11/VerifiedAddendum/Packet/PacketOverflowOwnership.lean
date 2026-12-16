import PacketOverflowFrames

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {V I : Type*} [Fintype I] [DecidableEq I]

/-- Normalized projected coordinates are exactly the original selected
coordinates on the moving frame, including on all actual pivot columns. -/
theorem project_frame {K : Type*} (e : K ↪ I)
    (B : Matrix I I (MvPolynomial V ℂ)) (p : V → ℂ) (h : eval p B.det ≠ 0)
    (z : I → ℂ) :
    (((projection e B).map (eval p)).map (fun v => v / eval p B.det)).mulVec
      ((B.map (eval p)).mulVec z) = fun i => z (e i) := by
  let T := B.map (eval p)
  have hT : T.det = eval p B.det := by
    unfold T
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  have ht := (eval p).map_adjugate B
  simp only [RingHom.mapMatrix_apply] at ht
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
      exact Finset.sum_congr rfl (fun _ _ => by simp only [T,Matrix.map_apply]; ring)
    _ = z (e i) := congrFun hx (e i)

theorem project_label_basis {K : Type*} (e : K ↪ I)
    (B : Matrix I I (MvPolynomial V ℂ)) (p : V → ℂ) (h : eval p B.det ≠ 0)
    (j : I) :
    (((projection e B).map (eval p)).map (fun v => v / eval p B.det)).mulVec
      (fun i => eval p (B i j)) = fun i => (Pi.single j 1 : I → ℂ) (e i) := by
  have he : (B.map (eval p)).mulVec (Pi.single j 1 : I → ℂ) = fun i => eval p (B i j) := by
    funext i
    simp [Matrix.mulVec_apply_eq_sum,Matrix.map_apply,Pi.single_apply]
  rw [← he,project_frame e B p h]

#print axioms project_label_basis
end
end RectangularH3.Packet.Overflow
