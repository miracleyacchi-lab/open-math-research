import PacketOverflowFrames

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {V : Type*} {k m f : ℕ}

/-- Lift on one fixed selected square block of F, zero on omitted labels.
This section is chosen once and can be used for every need vector. -/
def squarePart (F : Matrix (Fin k) (Fin m) (MvPolynomial V ℂ))
    (ix : Fin k ↪ Fin m) : Matrix (Fin k) (Fin k) (MvPolynomial V ℂ) :=
  F.submatrix id ix

def lifted (F : Matrix (Fin k) (Fin m) (MvPolynomial V ℂ))
    (ix : Fin k ↪ Fin m) (p : V → ℂ) (v : Fin k → ℂ) : Fin m → ℂ :=
  Function.extend ix ((eval p (squarePart F ix).det)⁻¹ •
    ((squarePart F ix).map (eval p)).adjugate.mulVec v) (fun _ => 0)

theorem matrix_extend {K L J : Type*} [Fintype K] [Fintype L]
    (ix : K ↪ L) (A : Matrix J L ℂ) (v : K → ℂ) :
    A.mulVec (Function.extend ix v (fun _ => 0)) =
      (A.submatrix id ix).mulVec v := by
  classical
  funext j
  simp only [Matrix.mulVec_apply_eq_sum,Matrix.submatrix_apply,id_eq]
  let s := Function.extend ix v (fun _ => 0)
  change (∑ l, A j l * s l) = _
  have hs (k : K) : s (ix k)=v k := ix.injective.extend_apply v _ k
  simp_rw [← hs]
  rw [← Finset.sum_map (e:=ix) (f:=fun l => A j l * s l)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  have he : ¬ ∃ k, ix k = l := by simpa using hl
  simp [s,he]

theorem selected_section
    (F : Matrix (Fin k) (Fin m) (MvPolynomial V ℂ))
    (ix : Fin k ↪ Fin m) (p : V → ℂ) (h : eval p (squarePart F ix).det ≠ 0)
    (v : Fin k → ℂ) :
    (F.map (eval p)).mulVec (lifted F ix p v) = v := by
  let T := (squarePart F ix).map (eval p)
  have ht : T.det = eval p (squarePart F ix).det := by
    unfold T; rw [RingHom.map_det,RingHom.mapMatrix_apply]
  unfold lifted
  rw [matrix_extend]
  change T.mulVec ((eval p (squarePart F ix).det)⁻¹ • T.adjugate.mulVec v) = v
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec,Matrix.one_mulVec, ht,inv_smul_smul₀ h]

/-- Applying a polynomial output B to this same lift introduces only
det(F_selected) as denominator, irrespective of the need vector. -/
theorem selected_output
    (F : Matrix (Fin k) (Fin m) (MvPolynomial V ℂ))
    (B : Matrix (Fin f) (Fin m) (MvPolynomial V ℂ))
    (ix : Fin k ↪ Fin m) (p : V → ℂ) (v : Fin k → ℂ) :
    (B.map (eval p)).mulVec (lifted F ix p v) =
      (eval p (squarePart F ix).det)⁻¹ •
        (((B.submatrix id ix) * (squarePart F ix).adjugate).map (eval p)).mulVec v := by
  unfold lifted
  rw [matrix_extend,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.map_mul]
  have ha := (eval p).map_adjugate (squarePart F ix)
  simp only [RingHom.mapMatrix_apply] at ha
  rw [ha]
  rfl

#print axioms selected_section
#print axioms selected_output
end
end RectangularH3.Packet.Overflow
