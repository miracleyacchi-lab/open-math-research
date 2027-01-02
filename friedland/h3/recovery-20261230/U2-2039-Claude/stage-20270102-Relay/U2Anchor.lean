import U2RelaySeparate
namespace RectangularH3.U2Jan.RowMove
open Interpolate MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
variable {I H K J : Type} [Fintype I] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

omit [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq J] in
theorem rowZero (Y : J → Matrix I K ℂ) (x : J → ℂ) (i : I) (z : ∀ j k,Y j i k=0) (k : K) :
    val x (linear Y) i k=0 := by
  simp [val,linear,blend188,z]

omit [Fintype J] [DecidableEq J] in
theorem invertible (M : Matrix H H (MvPolynomial J ℂ)) (x : J → ℂ) (h : val x M=1) :
    Often fun t => (val t M).det≠0 := by
  have eq (t : J → ℂ) : eval t M.det=(val t M).det := RingHom.map_det _ _
  refine ⟨M.det,?_,?_⟩
  · intro e
    have q := eq x
    rw [e,map_zero,h,Matrix.det_one] at q
    exact zero_ne_one q
  intro t ht
  rw [eq] at ht
  exact ht

omit [Fintype J] [DecidableEq J] in
theorem localRight (S : Matrix K I ℂ) (Y : Matrix I K (MvPolynomial J ℂ))
    (x : J → ℂ) (ok : S*val x Y=1) :
    Often fun t => (S*val t Y).det≠0 := by
  let M := (S.map (C : ℂ →+* MvPolynomial J ℂ))*Y
  have eq (t : J → ℂ) : val t M=S*val t Y := by unfold M;rw [v_mul,constant]
  exact (invertible M x ((eq x).trans ok)).mono fun t h => by rw [eq] at h;exact h

theorem together (g : J) (blk : I → J) (target : H → J) (source : Matrix H I ℂ)
    (L : J → Matrix H I ℂ) (W : J → Matrix I H ℂ) (Y : J → Matrix I K ℂ)
    (S : J → Matrix K I ℂ)
    (original : ∀ j h i, blk i≠target h → L j h i=source h i)
    (inv : ∀ j,L j * W j=1) (off : ∀ j i, blk i=g → ∀ h,W j i h=0)
    (zero : ∀ j,L j * Y j=0) (nul : ∀ j i, blk i=g → ∀ k,Y j i k=0)
    (sur : ∀ j,j≠g → S j*Y j=1) (supp : ∀ j i,blk i≠j → ∀ k,S j k i=0) :
    ∃ (P : Matrix H I ℂ) (Q : Matrix I H ℂ) (D : Matrix I K ℂ) (U : H → Matrix K I ℂ),
      (∀ h i,blk i≠target h → P h i=source h i) ∧ P*Q=1 ∧
      (∀ i, blk i=g → ∀ h,Q i h=0) ∧ P*D=0 ∧ (∀ i, blk i=g → ∀ k,D i k=0) ∧
      (∀ h,target h≠g → U h*D=1) ∧ (∀ h i,blk i≠target h → ∀ k,U h k i=0) := by
  let F := combine L W Y
  let P := fun x => val x (linear L)
  let Q := fun x => val x (linear W)
  let D := fun x => val x F
  have each (j : J) : Often (fun x => j≠g → (S j * D x).det≠0) := by
    by_cases ne : j=g
    · exact ⟨1,one_ne_zero,fun _ _ h => (h ne).elim⟩
    have reg := localRight (S j) F (Pi.single j 1)
      (by unfold F;rw [sample j L W Y (inv j) (zero j)];exact sur j ne)
    exact reg.mono fun _ h _ => h
  have reg : Often (fun x => (P x*Q x).det≠0) := by
    have e := invertible (linear L*linear W) (Pi.single g 1)
      (by rw [v_mul,v_linear,v_linear,inv])
    exact e.mono fun _ h => by rw [v_mul] at h;exact h
  have nz : Often (fun x : J → ℂ => ∑ j,x j≠0) := by
    let z := blend188 (fun _ : J => (1:ℂ))
    refine ⟨z,fun h => ?_,fun x e => by simpa [z,blend188,map_sum] using e⟩
    have t : eval (Pi.single g 1) z=1 := at188 (fun _ => 1) g
    rw [h,map_zero] at t
    exact zero_ne_one t
  obtain ⟨x,⟨dt,ns⟩,all⟩ := ((reg.both nz).both (Often.all each)).get
  let z := ∑ i,x i
  let V := z • (Q x * (P x*Q x)⁻¹)
  let U := fun h => (S (target h)*D x)⁻¹ * S (target h)
  have qz (i : I) (hi : blk i=g) (h : H) : Q x i h=0 := rowZero W x i (fun j => off j i hi) h
  refine ⟨z⁻¹ • P x,V,D x,U,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h i e
    have r : P x h i=z*source h i := by
      simp [P,val,linear,blend188,map_sum,original _ h i e,z,Finset.sum_mul]
    rw [Matrix.smul_apply,smul_eq_mul,r,←mul_assoc,inv_mul_cancel₀ ns,one_mul]
  · unfold V
    rw [Matrix.smul_mul,Matrix.mul_smul,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dt),
      smul_smul,inv_mul_cancel₀ ns,one_smul]
  · intro i e h
    simp [V,Matrix.mul_apply,qz i e]
  · rw [Matrix.smul_mul,show P x * D x=0 from valid x L W Y,smul_zero]
  · intro i e k
    have dz := rowZero Y x i (fun j => nul j i e) k
    have d : D x=Interpolate.clear (P x) (Q x) (val x (linear Y)) :=
      v_clear x (linear L) (linear W) (linear Y)
    rw [d]
    simp [Interpolate.clear,dz,Matrix.mul_apply,qz i e]
  · intro h ne
    unfold U
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (all _ ne))]
  intro h i ne k
  simp [U,Matrix.mul_apply,supp _ i ne]

#print axioms together
end
end RectangularH3.U2Jan.RowMove
