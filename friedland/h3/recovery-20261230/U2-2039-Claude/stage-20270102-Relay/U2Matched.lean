import U2AnchorNext
import Mathlib.Combinatorics.Hall.Finite
namespace RectangularH3.U2Jan.RowMove
open Interpolate MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H] {a : ℕ}

theorem coordinate (i : Bool) : Often (fun x : Bool → ℂ => x i≠0) := by
  refine ⟨X i,fun h => ?_,fun x e => by simpa only [eval_X] using e⟩
  have e : eval (fun _ : Bool => (1 : ℂ)) (X i)=1 := eval_X _
  rw [h,map_zero] at e
  exact zero_ne_one e

/-- A matching may choose either the fixed source row or a row inside
    the destination. A single deformation restores the prescribed rows. -/
theorem matched (blk : I → Fin a) (g : Fin a) (dest : H → Fin a) (src : Matrix H I ℂ)
    (R : Matrix H I ℂ) (V : Matrix I H ℂ)
    (inv : R*V=1) (off : ∀ i,blk i=g → ∀ h,V i h=0)
    (spec : ∀ h, (∀ i,R h i=src h i) ∨ (∀ i,blk i≠dest h → R h i=0)) :
    ∃ (P : Matrix H I ℂ) (W : Matrix I H ℂ),
      (∀ h i,blk i≠dest h → P h i=src h i) ∧ P*W=1 ∧ (∀ i,blk i=g → ∀ h,W i h=0) := by
  classical
  let J := fun j : Bool => if j then src else R
  let M := linear J
  have reg := regular V M (Pi.single false 1) (by unfold M;rw [v_linear];exact inv)
  have nz : Often (fun x : Bool → ℂ => x true+x false≠0) := by
    refine ⟨X true+X false,fun h => ?_,fun x e => by simpa only [map_add,eval_X] using e⟩
    have s := congrArg (eval (Pi.single true 1 : Bool → ℂ)) h
    simp at s
  obtain ⟨x,⟨ne,ne'⟩,dt⟩ := (((coordinate true).both nz).both reg).get
  let A := val x M
  let B := V * (A*V)⁻¹
  let w := fun h => if ∀ i,R h i=src h i then x true+x false else x true
  have wn (h : H) : w h≠0 := by unfold w;split <;> assumption
  have eq : A=x true • src + x false • R := blend R src x
  have id : A*B=1 := by
    unfold B
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dt)]
  refine ⟨Matrix.of (fun h i => (w h)⁻¹ * A h i), Matrix.of (fun i h => B i h * w h),?_,?_,?_⟩
  · intro h i e
    have r : A h i=w h * src h i := by
      rw [eq,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
      unfold w
      split
      next he => rw [he i,add_mul]
      next he => rw [(spec h).resolve_left he i e,mul_zero,add_zero]
    rw [Matrix.of_apply,r,←mul_assoc,inv_mul_cancel₀ (wn h),one_mul]
  · ext h l
    simp only [Matrix.mul_apply,Matrix.of_apply]
    have eq' : ∑ i,(w h)⁻¹ * A h i * (B i l * w l)=(w h)⁻¹*(A*B) h l*w l := by
      rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
    rw [eq',id,Matrix.one_apply]
    split
    next e => rw [e,mul_one,inv_mul_cancel₀ (wn l)]
    simp
  intro i e h
  simp [B,Matrix.mul_apply,off i e]

#print axioms matched
end
end RectangularH3.U2Jan.RowMove
