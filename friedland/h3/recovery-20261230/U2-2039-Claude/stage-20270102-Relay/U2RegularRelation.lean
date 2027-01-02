import U2Moving
namespace RectangularH3.U2Jan.Interpolate
open Module Finset RectangularH3.DuetU2 MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 36000
variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a b c : ℕ} {blk : I → Fin a} {nxt A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a} {u v : I → ℂ}
    {s : Shape H blk nxt A B tag pt p q toG} {g : Fin a}

omit [Fintype I] [Fintype H] [DecidableEq H] in
theorem normalize {L : Matrix H I ℂ} {z : ℂ} (f : Fits s L z) (hz : z≠0) :
    Fits s (z⁻¹ • L) 1 := by
  constructor
  · intro k i e
    simp only [Matrix.smul_apply,smul_eq_mul,f.1 k i e,←mul_assoc,inv_mul_cancel₀ hz]
  intro k h b' ne side i e
  simp only [Matrix.smul_apply,smul_eq_mul,f.2 k h b' ne side i e,←mul_assoc,inv_mul_cancel₀ hz]

/-- Make a relation matrix regular while preserving a receiver rank test.
    The test itself may use a singular product. The fallback need not
    satisfy the rank test. -/
theorem perturb (L₀ : Matrix H I ℂ) (W₀ : Matrix I H ℂ)
    (base : Fits s L₀ 1) (inv : L₀ * W₀=1) (off₀ : ∀ i, blk i=g → ∀ h, W₀ i h=0)
    (L : Matrix H I ℂ) (W : Matrix I H ℂ)
    (ok : Fits s L 1) (off : ∀ i, blk i=g → ∀ h, W i h=0)
    (Y : Matrix I (Fin b) ℂ) (empty : ∀ i, blk i=g → ∀ j, Y i j=0)
    (Z : I → Fin c → ℂ) (T : Matrix I I ℂ) (sp : Sparse183 blk tag T)
    (full : short191 blk tag A B u v pt p q toG g (move183 T (clear L W Y)) Z T=⊤) :
    ∃ m : Model s b, (∀ i, blk i=g → ∀ h, m.W i h=0) ∧
      (∀ i, blk i=g → ∀ j, m.D i j=0) ∧
      ∃ N : Matrix I I ℂ, Sparse183 blk tag N ∧ N.det≠0 ∧
        short191 blk tag A B u v pt p q toG g (move183 N m.D) Z N=⊤ := by
  let l : Bool → Matrix H I ℂ := fun i => if i then L else L₀
  let w : Bool → Matrix I H ℂ := fun i => if i then W else W₀
  let y : Bool → Matrix I (Fin b) ℂ := fun _ => Y
  let D := combine l w y
  let P := fun x => val x (linear l)
  let Q := fun x => val x (linear w)
  let R : Bool → Matrix I I ℂ := fun i => if i then T else 1
  let M := matrix188 R
  have fdet : Holds177 (fun x => (P x * Q x).det≠0) := by
    have eq (x : Bool → ℂ) : eval x (linear l * linear w).det=(P x * Q x).det := by
      have e : eval x (linear l * linear w).det=(val x (linear l * linear w)).det := RingHom.map_det _ _
      rw [e,v_mul]
    refine ⟨(linear l * linear w).det,fun h => ?_,fun x e h => e ((eq x).trans h)⟩
    have e := eq (Pi.single false 1)
    unfold P Q at e
    rw [h,map_zero,v_linear,v_linear] at e
    change (0:ℂ)=(L₀*W₀).det at e
    rw [inv,Matrix.det_one] at e
    exact zero_ne_one e
  have scale : Holds177 (fun x : Bool → ℂ => ∑ i, x i≠0) := by
    let z := blend188 (fun _ : Bool => (1:ℂ))
    refine ⟨z,fun h => ?_,fun x e => by simpa [z,blend188,map_sum] using e⟩
    have t : eval (Pi.single true 1) z=1 := at188 (fun _ => 1) true
    rw [h,map_zero] at t
    exact zero_ne_one t
  have ht : change186 blk tag (Pi.single true 1) M=T := sparse188 blk tag R true sp
  have hd : val (Pi.single true 1) D=clear L W Y := by
    rw [show D=clear (linear l) (linear w) (linear y) from rfl,v_clear,v_linear,v_linear,v_linear]
    rfl
  have good := moving_open (blk:=blk) (tag:=tag) (A:=A) (B:=B) (u:=u) (v:=v)
    (pt:=pt) (p:=p) (q:=q) (toG:=toG) (g:=g) M D Z (Pi.single true 1)
    (by rw [ht,hd];exact full)
  obtain ⟨x,⟨det,ns⟩,hit⟩ := ((fdet.and scale).and good).get
  let z := ∑ i, x i
  have fits : Fits s (P x) z := linear_fits s l (by rintro (_|_);exact base;exact ok) x
  have Wz (i : I) (e : blk i=g) (h : H) : Q x i h=0 := by
    have t (j : Bool) : w j i h=0 := by cases j;exact off₀ i e h;exact off i e h
    simp [Q,val,linear,blend188,t]
  have Yz (i : I) (e : blk i=g) (k : Fin b) : val x D i k=0 := by
    rw [show D=clear (linear l) (linear w) (linear y) from rfl,v_clear]
    have yt (j : Bool) : y j i k=0 := empty i e k
    have vY : val x (linear y) i k=0 := by simp [val,linear,blend188,yt]
    change clear (P x) (Q x) (val x (linear y)) i k=0
    simp [clear,vY,Matrix.mul_apply,Wz i e]
  let V := z • (Q x * (P x * Q x)⁻¹)
  have right : (z⁻¹ • P x) * V=1 := by
    unfold V
    rw [Matrix.smul_mul,Matrix.mul_smul,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),
      smul_smul,inv_mul_cancel₀ ns,one_smul]
  have zero : (z⁻¹ • P x)*val x D=0 := by
    rw [Matrix.smul_mul,show P x * val x D=0 from valid x l w y,smul_zero]
  refine ⟨⟨_,V,val x D,normalize fits ns,right,zero⟩,?_,Yz,?_⟩
  · intro i e h
    change V i h=0
    simp [V,Matrix.mul_apply,Wz i e]
  exact regularize (val x D) Z _ (sparse186 blk tag x M) hit

#print axioms perturb
end
end RectangularH3.U2Jan.Interpolate
