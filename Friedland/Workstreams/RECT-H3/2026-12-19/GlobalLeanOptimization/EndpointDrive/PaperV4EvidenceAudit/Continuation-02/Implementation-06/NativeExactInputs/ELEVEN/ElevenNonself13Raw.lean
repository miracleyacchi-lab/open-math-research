import ElevenNonself13Cert
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.ElevenCore
open Matrix
noncomputable section

private def e13Index (i j : Fin 3) : Fin 9 := ⟨3*i.val+j.val,by
  have := i.isLt
  have := j.isLt
  omega⟩

private theorem e13_left (c : Fin 9) : e13Index (e13A c) (e13B c)=c := by
  apply Fin.ext
  change 3*(c.val/3)+c.val%3=c.val
  omega

private theorem e13_right (i j : Fin 3) : (e13A (e13Index i j),e13B (e13Index i j))=(i,j) := by
  apply Prod.ext <;> apply Fin.ext
  · change (3*i.val+j.val)/3=i.val
    have := j.isLt
    omega
  · change (3*i.val+j.val)%3=j.val
    have := j.isLt
    omega

private def e13Equiv : Fin 9 ≃ Fin 3 × Fin 3 :=
  ⟨fun c => (e13A c,e13B c),fun p => e13Index p.1 p.2,e13_left,
    fun p => e13_right p.1 p.2⟩

/-- Actual original nonself (1,3)→(1,3) raw zero kernel, over
the same mod-1009 input. No equation Z_j·y_j=0 is assumed here. -/
theorem eleven_nonself_1_3_raw_zero (Z : Matrix (Fin 5) (Fin 8) (ZMod 1009))
    (hLower : e13L*Z=0) (hTarget : e13D*Z.transpose=0)
    (hSing : ∀ j : Fin 5, (∑ u : Fin 8,e13X j u*Z j u)=0)
    (hUpper : ∀ i : Fin 6,
      (∑ j : Fin 5,e13X j (Fin.castLE (by decide) i)*e13Y j*
        Z j (Fin.castLE (by decide) i))=0) : Z=0 := by
  let N := e13JS*Z*e13FS.transpose
  have hL : (e13J*e13JS)*Z=Z := by
    have h := congrArg (· * Z) e13_js_left
    rwa [Matrix.add_mul,Matrix.mul_assoc e13JL,hLower,Matrix.mul_zero,
      add_zero,Matrix.one_mul] at h
  have hR₀ : (e13F*e13FS)*Z.transpose=Z.transpose := by
    have h := congrArg (· * Z.transpose) e13_fs_left
    rwa [Matrix.add_mul,Matrix.mul_assoc e13FD,hTarget,Matrix.mul_zero,
      add_zero,Matrix.one_mul] at h
  have hR : Z*(e13FS.transpose*e13F.transpose)=Z := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose]
      using congrArg Matrix.transpose hR₀
  have hfull : e13J*N*e13F.transpose=Z := by
    unfold N
    rw [←Matrix.mul_assoc e13J,←Matrix.mul_assoc e13J,hL,Matrix.mul_assoc,hR]
  let n : Fin 9 → ZMod 1009 := fun c => N (e13A c) (e13B c)
  have hsum (j : Fin 5) (u : Fin 8) :
      Z j u = ∑ c : Fin 9, e13J j (e13A c)*n c*e13F u (e13B c) := by
    rw [←hfull]
    calc
      _ = ∑ p : Fin 3 × Fin 3, e13J j p.1*N p.1 p.2*e13F u p.2 := by
        simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm
      _ = _ := by
        exact (Fintype.sum_equiv e13Equiv _ _ (fun _ => rfl)).symm
  have hnr : e13E.mulVec n=0 := by
    funext r
    change (∑ c : Fin 9,e13E r c*n c)=0
    by_cases hr : r.val<5
    · let j : Fin 5 := ⟨r.val,hr⟩
      have h := hSing j
      simp_rw [hsum,Finset.mul_sum] at h
      rw [Finset.sum_comm] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro c _
      simp only [e13E,dif_pos hr,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      ring
    · let a : Fin 6 := ⟨r.val-5,by have := r.isLt; omega⟩
      have ha : r.val-5<8 := by have := r.isLt; omega
      have h := hUpper a
      simp_rw [hsum,Finset.mul_sum] at h
      rw [Finset.sum_comm] at h
      rw [←h]
      apply Finset.sum_congr rfl
      intro c _
      simp only [e13E,dif_neg hr,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hi : (Fin.castLE (by decide) a : Fin 8) = ⟨r.val-5,ha⟩ := Fin.ext rfl
      rw [hi]
      ring
  have hzero := e13_reduced_zero n hnr
  ext j u
  rw [hsum]
  simp [hzero]

#print axioms eleven_nonself_1_3_raw_zero
end
end RectangularH3.ElevenCore
