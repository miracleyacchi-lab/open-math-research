import ProjectiveJet

/-! Pull back a genuine dual annihilator along independent frame and
factored product velocities.  These equations give exact owner
coefficients and the exact owner-by-owner orthogonality tests. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K I D W O X Y : Type*} [Field K] [Fintype I] [Fintype D] [Fintype W]

def pairing (U : Matrix I D K) (A : Matrix D I K) : K :=
  ∑ d, ∑ i, U i d * A d i

theorem pairing_comp (U : Matrix I D K) (Q : Matrix W I K) (F : Matrix D W K) :
    pairing U (F*Q) = pairing (Q*U) F := by
  simp only [pairing,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem unpair (A : Matrix I D K) (h : ∀ F, pairing A F = 0) : A=0 := by
  classical
  ext i j
  simpa [pairing] using h (of fun j' i' => if j'=j then (if i'=i then 1 else 0) else 0)

theorem frame_forces (U : Matrix I D K) (Q : Matrix W I K)
    (h : ∀ F : Matrix D W K, pairing U (F*Q) = 0) : Q*U=0 :=
  unpair _ (fun F => pairing_comp U Q F ▸ h F)

omit [Fintype D] [Fintype W] in
theorem basis_support [DecidableEq I] [Fintype O] (sel : O ↪ I)
    (B J : Matrix I I K) (hBJ : B*J=1) (Q : Matrix W I K) (U : Matrix I D K)
    (hU : Q*U=0) (hker : ∀ s, (Q*B) *ᵥ s = 0 → ∀ i, i ∉ Set.range sel → s i=0) :
    ∀ i d, U i d = ∑ o, B i (sel o) * (J*U) (sel o) d := by
  classical
  have hp : (Q*B)*(J*U)=0 := by
    rw [← Matrix.mul_assoc (Q*B),Matrix.mul_assoc Q B J,hBJ,Matrix.mul_one,hU]
  have hs (i d) (hi : i ∉ Set.range sel) : (J*U) i d=0 := by
    apply hker ((J*U).col d) _ i hi
    rw [mulVec_column,hp]
    rfl
  intro i d
  nth_rw 1 [show U = B*(J*U) by rw [← Matrix.mul_assoc,hBJ,Matrix.one_mul]]
  let g : I → K := fun j => B i j * (J*U) j d
  change (∑ j, g j) = ∑ o, g (sel o)
  calc
    _ = ∑ j ∈ (Finset.univ.image sel), g j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      change B i t * (J*U) t d = 0
      rw [hs,mul_zero]
      simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using ht
    _ = _ := Finset.sum_image sel.injective.injOn

theorem pairing_neg (U : Matrix I D K) (A : Matrix D I K) :
    pairing U (-A) = - pairing U A := by
  simp only [pairing,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]

/-- Choose a test velocity at just one owner column. The resulting
directional equation uses that owner's real quotient velocity. -/
theorem single_move [DecidableEq I] (U : Matrix I D K) (Q' : Matrix D I K) (J : Matrix I I K)
    (i₀ : I) (v : I → K)
    (h : pairing U (-(Q'*(of fun i j => if j=i₀ then v i else 0)*J))=0) :
    ∑ d, (J*U) i₀ d * (Q' *ᵥ v) d = 0 := by
  classical
  rw [pairing_neg,neg_eq_zero,pairing_comp] at h
  have he : Q' * (of fun i j => if j=i₀ then v i else 0) =
      (of fun d j => if j=i₀ then (Q' *ᵥ v) d else 0) := by
    ext d j
    by_cases he : j=i₀ <;> simp [Matrix.mul_apply,Matrix.mulVec_apply_eq_sum,he]
  rw [he] at h
  simpa [pairing] using h

#print axioms frame_forces
#print axioms basis_support
#print axioms single_move
end
end RectangularH3.Projective
