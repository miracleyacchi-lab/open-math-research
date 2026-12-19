import CoreFanLiteralLowCommon306

/-! Extended affine chart: the extra coordinates may be the free conormal
coefficients. Evaluating its polynomial matrices gives precisely the
border and the marked pair tests of the original mark coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

def extendedPair308 (e : Arm293 a b c r → σ) (i : Fin r) :=
  (pairPoly300 (a:=a) (b:=b) (c:=c) i).map (rename e)

def extendedTests308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (i : Fin r) :=
  (Matrix.of fun (k : Fin c) p => f (p,k)) * extendedPair308 e i

def extendedHessian308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (i : Fin r) :
    Matrix (PairArm300 a b) (PairArm300 a b) (MvPolynomial σ ℂ) :=
  Matrix.of fun s t => match s,t with
    | .inl j, .inr k | .inr k, .inl j =>
      ∑ l : Fin c, f ((j,k),l) * X (e (i,.inr (.inr l)))
    | _,_ => 0

def extendedBorder308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (i : Fin r) :=
  Matrix.fromBlocks (extendedTests308 e f i) (0 : Matrix (Fin c) (Fin c) _)
    (extendedHessian308 e f i) (-(extendedTests308 e f i).transpose)

def extendedStack308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) :
    Matrix (Fin r × Row302 a b c) (Frame302 a b c r) (MvPolynomial σ ℂ) :=
  Matrix.of fun p q => match q with
    | .inl (j,s) => if p.1=j then extendedBorder308 e f p.1 p.2 s else 0
    | .inr _ => 0

def extendedContact308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (u : σ → ℂ) :
    Submodule ℂ (Fin a × Fin b → ℂ) :=
  actualContactSum302 (fun z => C (eval u (f z))) (u ∘ e)

theorem extendedPair_eval308 (e : Arm293 a b c r → σ) (i : Fin r) (u : σ → ℂ) :
    (extendedPair308 e i).map (eval u) = (pairPoly300 i).map (eval (u ∘ e)) := by
  ext j k
  simp [extendedPair308, Matrix.map_apply, eval_rename]

theorem extendedTests_eval308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (i : Fin r) (u : σ → ℂ) :
    (extendedTests308 e f i).map (eval u) =
      (contactTests300 i (fun z => C (eval u (f z)))).map (eval (u ∘ e)) := by
  rw [extendedTests308,contactTests300, Matrix.map_mul, Matrix.map_mul,extendedPair_eval308]
  congr 1
  ext j k
  simp [Matrix.map_apply]

theorem extendedHessian_eval308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (i : Fin r) (u : σ → ℂ) :
    (extendedHessian308 e f i).map (eval u) =
      (hessianPoly300 i (fun z => C (eval u (f z)))).map (eval (u ∘ e)) := by
  ext s t
  cases s <;> cases t <;> simp [extendedHessian308,hessianPoly300,Matrix.map_apply]

theorem extendedBorder_eval308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (i : Fin r) (u : σ → ℂ) :
    (extendedBorder308 e f i).map (eval u) =
      (literalBorder300 i (fun z => C (eval u (f z)))).map (eval (u ∘ e)) := by
  rw [literal_border_eval300]
  have hc := extendedTests_eval308 e f i u
  have hh := extendedHessian_eval308 e f i u
  ext j k
  cases j <;> cases k <;> simp [extendedBorder308,Matrix.map_apply,
    ← hc,← hh]

theorem extendedStack_eval308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (u : σ → ℂ) :
    (extendedStack308 e f).map (eval u) =
      (stackBorder302 (fun z => C (eval u (f z)))).map (eval (u ∘ e)) := by
  ext p q
  cases q with
  | inr i => simp [extendedStack308,stackBorder302,Matrix.map_apply]
  | inl js =>
    simp only [extendedStack308,stackBorder302,Matrix.map_apply,Matrix.of_apply]
    split_ifs
    · exact congrFun (congrFun (extendedBorder_eval308 e f p.1 u) p.2) js.2
    · simp

theorem fan_extended_contact_polynomial308 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) :
    ∃ d : ℕ, ∃ Q : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ),
      Generic (fun u => ker (Q.map (eval u)).mulVecLin = extendedContact308 e f u) := by
  obtain ⟨d,Q,h⟩ := fan_polynomial_projected_kernel287 (extendedStack308 e f)
    ((stackContact302 (a:=a) (b:=b) (c:=c) (r:=r)).map (rename e))
  refine ⟨d,Q,h.mono fun u hu => ?_⟩
  have hC : ((stackContact302 (a:=a) (b:=b) (c:=c) (r:=r)).map (rename e)).map (eval u) =
      stackContact302.map (eval (u ∘ e)) := by
    ext j k
    simp [Matrix.map_apply,eval_rename]
  rw [hu, extendedStack_eval308, hC]
  exact actual_contact_sum_eq302 _ _

#print axioms extendedBorder_eval308
#print axioms fan_extended_contact_polynomial308
end
end RectangularH3.FortyEight.SmallWide
