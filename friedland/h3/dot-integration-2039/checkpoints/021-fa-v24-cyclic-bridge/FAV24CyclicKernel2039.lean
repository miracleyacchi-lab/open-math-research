import FAV24Divided2039

open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section

/-- The already proved affine41 argument from V24Four/FourVDirect,
with the same actual matrix identities and minimal imports for FA.
This is not a new geometric assertion. -/
theorem affine41FA2039 {I J H:Type*} [Fintype I] [Fintype J] [Fintype H]
    (M N:Matrix I J ℂ) (V:Matrix J H ℂ) (hK:M*V=0)
    (h:Function.Surjective (M.fromCols (N*V)).mulVec) :
    ∃t:ℂ, t≠0 ∧ Function.Surjective (M+t • N).mulVec:=by
  let A:Matrix I (J ⊕ H) (MvPolynomial Unit ℂ):=
    Matrix.of fun i k=>Sum.elim (fun j=>C (M i j)+X ()*C (N i j)) (fun l=>C ((N*V) i l)) k
  have read (u:Unit→ℂ):A.map (eval u)=(M+u () • N).fromCols (N*V):=by
    ext i (j|j) <;> simp [A]
  have gen:=Contact.generic_surjective A ⟨0,by rw [read];simpa using h⟩
  have nz:Contact.Generic (fun u:Unit→ℂ=>u ()≠0):=
    ⟨X (),X_ne_zero (),fun u h=>by rwa [eval_X] at h⟩
  obtain ⟨u,sur,ne⟩:=(gen.and nz).nonempty
  rw [read] at sur
  refine ⟨u (),ne,?_⟩
  intro q
  obtain ⟨w,hw⟩:=sur q
  rw [Matrix.fromCols_mulVec] at hw
  have mm:(M+u () • N)*V=u () • (N*V):=by
    rw [Matrix.add_mul,hK,zero_add]
    ext i j
    simp [Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  refine ⟨w ∘ Sum.inl+(u ())⁻¹ • V.mulVec (w ∘ Sum.inr),?_⟩
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,mm,Matrix.smul_mulVec,
    inv_smul_smul₀ ne,hw]

variable {a b c r : ℕ} {Q P : Type*} [Fintype Q] [Fintype P]

/-- The physical ordinary arms at the coordinate-owner configuration. -/
def baseTangentFA2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (s : Fin r → ℂ) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r) ℂ :=
  tangentMatrix (chartX owner next s v 0 0) y z

/-- Actual second perturbation of §7.77–7.78. Every selected correction
column is supplied by the SAME actual old tangent coefficients B and
normalized divided-column coefficients W.  Cancellation is exact.
The fill hypothesis is an ordinary finite matrix rank, not an assumption
that projected components can be chosen separately. -/
theorem grid_of_cyclicKernel2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (noFix : ∀ i, next i≠i) (l u : Q → Fin r)
    (same : ∀ q, owner (l q)=owner (u q)) (s : Fin r → ℂ)
    (sep : ∀ q, l q≠u q → s (l q)≠s (u q)) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (B : Matrix (ArmIndex a b c r) P ℂ) (W : Matrix Q P ℂ)
    (cancel : baseTangentFA2039 owner next s v y z * B + div0 owner next l u y z * W = 0)
    (fill : Function.Surjective (((baseTangentFA2039 owner next s v y z).fromCols
        (div0 owner next l u y z)).fromCols (div1 owner next l u s v y z * W)).mulVec) : GridSpan a b c r := by
  classical
  let T0 := baseTangentFA2039 owner next s v y z
  let D0 := div0 owner next l u y z
  let D1 := div1 owner next l u s v y z
  let M := T0.fromCols D0
  let N : Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ Q) ℂ :=
      (0:Matrix (TensorIndex a b c) (ArmIndex a b c r) ℂ).fromCols D1
  let V := B.fromRows W
  have hK : M*V=0 := by
    have e : M*V=T0*B+D0*W := by
      exact Matrix.fromCols_mul_fromRows T0 D0 B W
    rw [e]
    exact cancel
  have hN : N*V=D1*W := by
    dsimp [N,V]
    rw [Matrix.fromCols_mul_fromRows,Matrix.zero_mul,zero_add]
  have hfill : Function.Surjective (M.fromCols (N*V)).mulVec := by
    rw [hN]
    exact fill
  obtain ⟨θ,_,sur⟩ := affine41FA2039 M N V hK hfill
  have xeq : chartX owner next s v 0 θ = chartX owner next s v 0 0 := by
    funext t i
    unfold chartX
    split <;> simp
  have mat : M+θ•N = (tangentMatrix (chartX owner next s v 0 θ) y z).fromCols
      (D0+θ•D1) := by
    rw [xeq]
    ext i (j|j) <;> simp [M,N,T0,baseTangentFA2039]
  rw [mat] at sur
  exact grid_of_divided2039 owner next noFix l u same s sep v y z θ sur

#print axioms affine41FA2039
#print axioms grid_of_cyclicKernel2039
end
end RectangularH3.FA2039S
