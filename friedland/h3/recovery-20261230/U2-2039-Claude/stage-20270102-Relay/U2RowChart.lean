import U2RowMove
namespace RectangularH3.U2Jan.RowMove
open Interpolate MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 960000
set_option maxRecDepth 9000
variable {I H K : Type} [Fintype I] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    {a : ℕ} (blk : I → Fin a) (g : Fin a) (target : H → Fin a)
    (L : Matrix H I ℂ) (W : Matrix I H ℂ) (Y D : Matrix I K ℂ) (U : H → Matrix K I ℂ)

omit [Fintype I] [Fintype H] [DecidableEq H] in
theorem constant {σ : Type} (x : σ → ℂ) : val x (L.map C) = L := by
  ext i j
  simp [val]

omit [DecidableEq K] [Fintype K] [Fintype I] in
theorem blend (x : Bool → ℂ) :
    val x (linear (fun j : Bool => if j then D else Y)) = x true • D + x false • Y := by
  ext i j
  simp only [val,Matrix.map_apply,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_add,eval_C,eval_X,linear,blend188,Fintype.sum_bool]
  rfl

omit [DecidableEq K] [Fintype K] [DecidableEq H] [Fintype H] in
theorem incoming (zero : L*Y=0) (ok : ∀ h, target h=g → ∀ k, (L*D) h k=0)
    (x : Bool → ℂ) (h : H) (atg : target h=g) (k : K) :
    (L * val x (linear (fun j : Bool => if j then D else Y))) h k = 0 := by
  rw [blend,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,zero,smul_zero,add_zero,
    Matrix.smul_apply,ok h atg k,smul_zero]

theorem regular (G : Matrix H I (MvPolynomial Bool ℂ)) (x₀ : Bool → ℂ)
    (base : val x₀ G * W=1) : Often (fun x => (val x G * W).det≠0) := by
  let W' : Matrix I H (MvPolynomial Bool ℂ) := W.map C
  have eq (x : Bool → ℂ) : eval x (G*W').det=(val x G * W).det := by
    have e : eval x (G*W').det=(val x (G*W')).det := RingHom.map_det _ _
    rw [e,v_mul,show val x W'=W from constant W x]
  refine ⟨(G*W').det,?_,?_⟩
  · intro h
    have q := eq x₀
    rw [base,Matrix.det_one,h,map_zero] at q
    exact zero_ne_one q
  intro x e
  rw [←eq]
  exact e

/-- One regular configuration suffices. The test point only has to
    satisfy the incoming linear constraints at the receiver. -/
theorem chart (inv : L*W=1) (off : ∀ i, blk i=g → ∀ h, W i h=0)
    (zero : L*Y=0) (sur : ∀ h, target h≠g → U h*Y=1)
    (support : ∀ h i, blk i≠target h → ∀ k, U h k i=0)
    (ok : ∀ h, target h=g → ∀ k, (L*D) h k=0) :
    Often (fun x : Bool → ℂ => ∃ (J : Matrix H I ℂ) (B : Matrix I H ℂ),
      J*B=1 ∧ (∀ i, blk i=g → ∀ h, B i h=0) ∧
      (∀ h i, blk i≠target h → J h i=L h i) ∧
      J * val x (linear (fun j : Bool => if j then D else Y))=0) := by
  let active := fun h => target h≠g
  let F := linear (fun j : Bool => if j then D else Y)
  let V := fun h => (U h).map (C : ℂ →+* MvPolynomial Bool ℂ)
  let G := move active (L.map C) F V
  let s := scale active F V
  let x₀ : Bool → ℂ := Pi.single false 1
  have s_eq (x : Bool → ℂ) : eval x s=scale active (val x F) U := by
    unfold s
    rw [eval_scale]
    simp only [V,constant]
  have g_eq (x : Bool → ℂ) : val x G = move active L (val x F) U := by
    unfold G
    rw [eval_move]
    simp only [V,constant]
  have start0 : val x₀ F=Y := v_linear false (fun j : Bool => if j then D else Y)
  have base := start active L Y U zero sur
  have ns : Often (fun x => eval x s≠0) := by
    refine ⟨s,fun e => ?_,fun _ h => h⟩
    have q := s_eq x₀
    rw [start0,base.1,e,map_zero] at q
    exact zero_ne_one q
  have reg := regular W G x₀ (by rw [g_eq,start0,base.2];exact inv)
  apply (ns.both reg).mono
  rintro x ⟨nz,dt⟩
  let z := eval x s
  let P := val x G
  let B := z • (W * (P*W)⁻¹)
  refine ⟨z⁻¹ • P,B,?_,?_,?_,?_⟩
  · unfold B
    rw [Matrix.smul_mul,Matrix.mul_smul,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dt),
      smul_smul,inv_mul_cancel₀ nz,one_smul]
  · intro i hi h
    simp [B,Matrix.mul_apply,off i hi]
  · intro h i hi
    rw [Matrix.smul_apply,smul_eq_mul,show P=move active L (val x F) U from g_eq x,
      unchanged active L (val x F) U h i (support h i hi),←s_eq,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  change (z⁻¹ • P) * val x F=0
  rw [Matrix.smul_mul,show P=move active L (val x F) U from g_eq x,
    cancel active L (val x F) U (fun h e => incoming g target L Y D zero ok x h (not_not.mp e)),smul_zero]

#print axioms chart
end
end RectangularH3.U2Jan.RowMove
