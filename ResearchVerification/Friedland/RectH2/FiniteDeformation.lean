import ResearchVerification.Friedland.CommonBorderGlue

/-! RECT-H2 canonical paper §§3,5: finite nonzero specialization of
the stacked projected equations. This is the original lifting step,
not a substitute for the geometric witness at parameter zero. -/
namespace ResearchVerification.Friedland.RectH2.FiniteDeformation

open MvPolynomial Module
open scoped BigOperators
variable {I J K L : Type}

theorem transpose_surjective [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (h : Function.Injective M.mulVec) :
    Function.Surjective M.transpose.mulVec := by
  classical
  have hk : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr h
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  rw [hk,finrank_bot,add_zero] at hr
  change Function.Surjective M.transpose.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change M.transpose.rank = finrank ℂ (J → ℂ)
  rw [Matrix.rank_transpose]
  exact hr

theorem injective_of_transpose_surjective [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (h : Function.Surjective M.transpose.mulVec) :
    Function.Injective M.mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  have hBM : B.transpose * M = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
      using congrArg (fun N : Matrix J J ℂ => N.transpose) hB
  intro v w hv
  have H := congrArg (fun y : I → ℂ => B.transpose.mulVec y) hv
  simpa only [Matrix.mulVec_mulVec,hBM,Matrix.one_mulVec] using H

/-- Multiply the determinant witness by the parameter so that the
specialization is genuinely nonzero, not merely a limiting value. -/
theorem nonzero_specialization [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial Unit ℂ))
    (h₀ : Function.Injective (M.map (eval (fun _ : Unit => 0))).mulVec) :
    ∃ t : ℂ, t ≠ 0 ∧
      Function.Injective (M.map (eval (fun _ : Unit => t))).mulVec := by
  classical
  have he (x : Unit → ℂ) :
      M.transpose.map (eval x) = (M.map (eval x)).transpose := by
    ext i j
    rfl
  have hs : Function.Surjective
      (M.transpose.map (eval (fun _ : Unit => 0))).mulVec := by
    rw [he]
    exact transpose_surjective _ h₀
  obtain ⟨Q,hQ,hq⟩ := CommonBorderGlue.surjectivity_polynomial
    M.transpose (fun _ : Unit => 0) hs
  have hX : (X () : MvPolynomial Unit ℂ) ≠ 0 := by
    intro hz
    have H := congrArg (eval (fun _ : Unit => (1 : ℂ))) hz
    simp at H
  have hn : ∃ x : Unit → ℂ, eval x (Q * X ()) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hQ hX
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hn
  rw [map_mul,eval_X] at hx
  have hqx : eval x Q ≠ 0 := by
    intro hz
    exact hx (by rw [hz,zero_mul])
  have ht : x () ≠ 0 := by
    intro hz
    exact hx (by rw [hz,mul_zero])
  have hfun : (fun _ : Unit => x ()) = x := by
    funext u
    cases u
    rfl
  refine ⟨x (),ht,?_⟩
  rw [hfun]
  apply injective_of_transpose_surjective
  rw [← he]
  exact hq x hqx

def stack {S : Type} (A : Matrix I J S) (B : Matrix K J S) :
    Matrix (I ⊕ K) J S :=
  fun i j => i.elim (fun a => A a j) (fun b => B b j)

theorem stack_zero [Fintype J] (A : Matrix I J ℂ) (B : Matrix K J ℂ)
    (v : J → ℂ) :
    (stack A B).mulVec v = 0 ↔ A.mulVec v = 0 ∧ B.mulVec v = 0 := by
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)),
      funext (fun k => congrFun h (.inr k))⟩
  · rintro ⟨ha,hb⟩
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr k => exact congrFun hb k

theorem eval_stack (A : Matrix I J (MvPolynomial Unit ℂ))
    (B : Matrix K J (MvPolynomial Unit ℂ)) (x : Unit → ℂ) :
    (stack A B).map (eval x) = stack (A.map (eval x)) (B.map (eval x)) := by
  ext i j
  cases i <;> rfl

theorem injective_of_zero [Fintype J] (A : Matrix I J ℂ)
    (h : ∀ v : J → ℂ, A.mulVec v = 0 → v = 0) :
    Function.Injective A.mulVec := by
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  rw [h v (LinearMap.mem_ker.mp hv)]
  exact Submodule.zero_mem _

/-- The added equations must be consequences of the primary equations
at every nonzero parameter. No new independent constraints are allowed. -/
theorem finite_lift [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J (MvPolynomial Unit ℂ))
    (B : Matrix K J (MvPolynomial Unit ℂ))
    (h₀ : ∀ v : J → ℂ,
      (A.map (eval (fun _ : Unit => 0))).mulVec v = 0 →
      (B.map (eval (fun _ : Unit => 0))).mulVec v = 0 → v = 0)
    (himp : ∀ t : ℂ, t ≠ 0 → ∀ v : J → ℂ,
      (A.map (eval (fun _ : Unit => t))).mulVec v = 0 →
      (B.map (eval (fun _ : Unit => t))).mulVec v = 0) :
    ∃ t : ℂ, t ≠ 0 ∧
      Function.Injective (A.map (eval (fun _ : Unit => t))).mulVec := by
  have hstack : Function.Injective
      ((stack A B).map (eval (fun _ : Unit => 0))).mulVec := by
    apply injective_of_zero
    intro v hv
    rw [eval_stack] at hv
    obtain ⟨ha,hb⟩ := (stack_zero _ _ v).mp hv
    exact h₀ v ha hb
  obtain ⟨t,ht,hs⟩ := nonzero_specialization (stack A B) hstack
  refine ⟨t,ht,injective_of_zero _ ?_⟩
  intro v hv
  have hb := himp t ht v hv
  have hz : ((stack A B).map (eval (fun _ : Unit => t))).mulVec v = 0 := by
    rw [eval_stack]
    exact (stack_zero _ _ v).mpr ⟨hv,hb⟩
  exact hs (hz.trans (Matrix.mulVec_zero _).symm)

theorem projected_kernel [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) (C₀ : Matrix K I ℂ)
    (hCA : C₀ * A = 0) {t : ℂ} (ht : t ≠ 0)
    (v : J → ℂ) (hv : (A+t • B).mulVec v = 0) :
    (C₀*B).mulVec v = 0 := by
  have H := congrArg (fun w : I → ℂ => C₀.mulVec w) hv
  rw [Matrix.mulVec_mulVec,Matrix.mul_add,Matrix.mul_smul,hCA,zero_add,
      Matrix.smul_mulVec,Matrix.mulVec_zero] at H
  funext k
  have Hk : t * (C₀*B).mulVec v k = 0 := congrFun H k
  exact (mul_eq_zero.mp Hk).resolve_left ht

noncomputable def pencil (A B : Matrix I J ℂ) : Matrix I J (MvPolynomial Unit ℂ) :=
  fun i j => C (A i j) + X () * C (B i j)

theorem eval_pencil (A B : Matrix I J ℂ) (t : ℂ) :
    (pencil A B).map (eval (fun _ : Unit => t)) = A+t • B := by
  ext i j
  simp [pencil,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

/-- Original two-direction lift with the diagonal detector retained. -/
theorem projected_pencil_lift [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A B : Matrix I J ℂ) (C₀ : Matrix K I ℂ) (D : Matrix L J ℂ)
    (hCA : C₀*A=0)
    (hbase : ∀ v : J → ℂ, A.mulVec v=0 →
      (C₀*B).mulVec v=0 → D.mulVec v=0 → v=0) :
    ∃ t : ℂ, t ≠ 0 ∧ Function.Injective (stack (A+t • B) D).mulVec := by
  let P := stack (pencil A B) (D.map (C : ℂ →+* MvPolynomial Unit ℂ))
  let Q := (C₀*B).map (C : ℂ →+* MvPolynomial Unit ℂ)
  have hP (t : ℂ) :
      P.map (eval (fun _ : Unit => t)) = stack (A+t • B) D := by
    dsimp only [P]
    rw [eval_stack,eval_pencil]
    congr 1
    ext i j
    simp [Matrix.map_apply]
  have hQ (t : ℂ) : Q.map (eval (fun _ : Unit => t)) = C₀*B := by
    ext i j
    change eval (fun _ : Unit => t) (C ((C₀*B) i j)) = _
    exact eval_C _ _
  have h₀ : ∀ v : J → ℂ,
      (P.map (eval (fun _ : Unit => 0))).mulVec v = 0 →
      (Q.map (eval (fun _ : Unit => 0))).mulVec v = 0 → v = 0 := by
    intro v hp hq
    rw [hP,zero_smul,add_zero] at hp
    rw [hQ] at hq
    obtain ⟨ha,hd⟩ := (stack_zero _ _ v).mp hp
    exact hbase v ha hq hd
  have himp : ∀ t : ℂ, t ≠ 0 → ∀ v : J → ℂ,
      (P.map (eval (fun _ : Unit => t))).mulVec v = 0 →
      (Q.map (eval (fun _ : Unit => t))).mulVec v = 0 := by
    intro t ht v hv
    rw [hP] at hv
    rw [hQ]
    exact projected_kernel A B C₀ hCA ht v ((stack_zero _ _ v).mp hv).1
  obtain ⟨t,ht,hs⟩ := finite_lift P Q h₀ himp
  rw [hP] at hs
  exact ⟨t,ht,hs⟩

#print axioms nonzero_specialization
#print axioms finite_lift
#print axioms projected_pencil_lift
end ResearchVerification.Friedland.RectH2.FiniteDeformation
