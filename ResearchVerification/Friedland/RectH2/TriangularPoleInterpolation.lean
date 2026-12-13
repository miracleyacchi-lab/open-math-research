import ResearchVerification.Friedland.RectH2.PoleFinitePerturbation
import ResearchVerification.Friedland.RectH2.LagrangeRightChart

/-! Pinned b2e8c890 §3--4, b96e7b6 second-stage repair, and
unbalanced-chain-complete-h2-paper §5.
The high-group row-scaled interpolation of x/(x-lambda) gives the
literal off-node residual used in the floor-zero right pole formula.
This is the original polynomial interpolation step, not a choice
of independent entries in the projected normal. -/
namespace ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation

open Polynomial
open scoped BigOperators

/-- Evaluation of a polynomial represented by four coefficients.
Use the zero coefficients above its degree rather than an
assumption that the interpolant has degree exactly three. -/
theorem eval_fin_le (m : ℕ) (P : Polynomial ℂ)
    (hd : P.natDegree+1 ≤ m) (z : ℂ) :
    (∑ j : Fin m, P.coeff j.val*z^j.val) = P.eval z := by
  rw [Finset.sum_fin_eq_sum_range,Polynomial.eval_eq_sum_range]
  symm
  apply Finset.sum_subset
  · exact Finset.range_mono hd
  · intro j hj hnot
    have hlt : P.natDegree < j := by
      simp only [Finset.mem_range,not_lt] at hnot
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,zero_mul]

/-- The row-scaled high interpolation polynomial in the original
four-node group. -/
noncomputable def highInterpolant (x : Fin 4 → ℂ) (lam : ℂ) :
    Polynomial ℂ :=
  Lagrange.interpolate Finset.univ x (fun i => x i/(x i-lam))

theorem high_degree (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam : ℂ) : (highInterpolant x lam).natDegree ≤ 3 := by
  classical
  unfold highInterpolant
  rw [Lagrange.interpolate_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add,Lagrange.natDegree_basis hx.injOn hi]
  simp

theorem high_at_node (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam : ℂ) (i : Fin 4) :
    (highInterpolant x lam).eval (x i) = x i/(x i-lam) :=
  Lagrange.eval_interpolate_at_node hx.injOn (Finset.mem_univ i)

/-- The polynomial identity (X-lambda)P_lambda =
X - lambda*f(X)/f(lambda), where f is the nodal quartic.
The five distinct evaluations (four actual high nodes and the pole)
prove the degree-four identity, including all zero-coefficient cases. -/
theorem high_identity (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam : ℂ) (hl : ∀ i, x i ≠ lam) :
    let f := Lagrange.nodal Finset.univ x
    (Polynomial.X-Polynomial.C lam)*highInterpolant x lam =
      Polynomial.X-Polynomial.C (lam/f.eval lam)*f := by
  classical
  dsimp only
  let f := Lagrange.nodal Finset.univ x
  let P := highInterpolant x lam
  let Q := (Polynomial.X-Polynomial.C lam)*P-Polynomial.X+
      Polynomial.C (lam/f.eval lam)*f
  have hf : f.eval lam ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl i)
  have hfd : f.natDegree=4 := by simp [f]
  have hPd : P.natDegree ≤ 3 := high_degree x hx lam
  have hmul : ((Polynomial.X-Polynomial.C lam)*P).natDegree ≤ 4 :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C]; omega)
  have hsub : ((Polynomial.X-Polynomial.C lam)*P-Polynomial.X).natDegree ≤ 4 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le hmul (by simp))
  have hconst : (Polynomial.C (lam/f.eval lam)*f).natDegree ≤ 4 :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,hfd,zero_add])
  have hQd : Q.natDegree ≤ 4 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hsub hconst)
  let nodes : Fin 4 ⊕ Unit → ℂ := Sum.elim x (fun _ => lam)
  have hn : Function.Injective nodes := by
    intro i j he
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (hx he)
    · exact (hl i he).elim
    · exact (hl j he.symm).elim
    · congr 1
      exact Subsingleton.elim _ _
  have hQeval (i : Fin 4 ⊕ Unit) : Q.eval (nodes i)=0 := by
    rcases i with i|i
    · change Q.eval (x i)=0
      have hf0 : f.eval (x i)=0 :=
        Lagrange.eval_nodal_at_node (v:=x) (Finset.mem_univ i)
      have hp0 : P.eval (x i)=x i/(x i-lam) := high_at_node x hx lam i
      simp only [Q,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,hf0,hp0,mul_zero,add_zero]
      field_simp [sub_ne_zero.mpr (hl i)]
      ring
    · change Q.eval lam=0
      simp only [Q,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul,zero_sub]
      field_simp [hf]
      ring
  have hzero : Q=0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hn hQeval
      (by simpa using (show Q.natDegree < 5 by omega))
  change (Polynomial.X-Polynomial.C lam)*P=
    Polynomial.X-Polynomial.C (lam/f.eval lam)*f
  apply sub_eq_zero.mp
  calc
    _ = Q := by dsimp only [Q]; ring
    _ = 0 := hzero

/-- Exact off-node residual. In a triangular chart the low singleton
coefficient is beta times this value, which is the right pole formula
in the original proof. No limiting argument is needed for this identity. -/
theorem high_residual (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam z : ℂ) (hl : ∀ i,x i ≠ lam) (hz : z ≠ lam) :
    let f := Lagrange.nodal Finset.univ x
    z/(z-lam)-(highInterpolant x lam).eval z =
      lam*f.eval z/((z-lam)*f.eval lam) := by
  dsimp only
  let f := Lagrange.nodal Finset.univ x
  have hf : f.eval lam ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl i)
  have H := congrArg (Polynomial.eval z) (high_identity x hx lam hl)
  have he : (z-lam)*(highInterpolant x lam).eval z=
      z-(lam/f.eval lam)*f.eval z := by
    simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C] using H
  change z/(z-lam)-(highInterpolant x lam).eval z =
    lam*f.eval z/((z-lam)*f.eval lam)
  field_simp [sub_ne_zero.mpr hz,hf] at he ⊢
  nlinarith only [he]

#print axioms eval_fin_le
#print axioms high_degree
#print axioms high_at_node
#print axioms high_identity
#print axioms high_residual
end ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation
