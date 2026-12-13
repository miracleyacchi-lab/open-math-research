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

/-- Row-scaled interpolation of x/(x-lambda) on the actual
high group, for either exponent range (four right or five left nodes). -/
noncomputable def poleInterpolant {m : ℕ} (x : Fin m → ℂ) (lam : ℂ) :
    Polynomial ℂ :=
  Lagrange.interpolate Finset.univ x (fun i => x i/(x i-lam))

theorem pole_degree {m : ℕ} (x : Fin m → ℂ) (hx : Function.Injective x)
    (lam : ℂ) : (poleInterpolant x lam).natDegree ≤ m-1 := by
  classical
  unfold poleInterpolant
  rw [Lagrange.interpolate_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add,Lagrange.natDegree_basis hx.injOn hi]
  simp

theorem pole_at_node {m : ℕ} (x : Fin m → ℂ) (hx : Function.Injective x)
    (lam : ℂ) (i : Fin m) :
    (poleInterpolant x lam).eval (x i) = x i/(x i-lam) :=
  Lagrange.eval_interpolate_at_node hx.injOn (Finset.mem_univ i)

/-- Original row-scaled identity. It holds for any positive number
of high nodes. The original n+1 distinct evaluations of a polynomial
of degree at most n suffice; no assumption of full leading degree. -/
theorem pole_identity {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℂ) (hx : Function.Injective x)
    (lam : ℂ) (hl : ∀ i, x i ≠ lam) :
    let f := Lagrange.nodal Finset.univ x
    (Polynomial.X-Polynomial.C lam)*poleInterpolant x lam =
      Polynomial.X-Polynomial.C (lam/f.eval lam)*f := by
  classical
  dsimp only
  let f := Lagrange.nodal Finset.univ x
  let P := poleInterpolant x lam
  let Q := (Polynomial.X-Polynomial.C lam)*P-Polynomial.X+
      Polynomial.C (lam/f.eval lam)*f
  have hf : f.eval lam ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl i)
  have hfd : f.natDegree=m := by simp [f]
  have hPd : P.natDegree ≤ m-1 := pole_degree x hx lam
  have hmul : ((Polynomial.X-Polynomial.C lam)*P).natDegree ≤ m :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C]; omega)
  have hX : (Polynomial.X : Polynomial ℂ).natDegree ≤ m := by simpa using hm
  have hsub : ((Polynomial.X-Polynomial.C lam)*P-Polynomial.X).natDegree ≤ m :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hmul hX)
  have hconst : (Polynomial.C (lam/f.eval lam)*f).natDegree ≤ m :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,hfd,zero_add])
  have hQd : Q.natDegree ≤ m :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hsub hconst)
  let nodes : Fin m ⊕ Unit → ℂ := Sum.elim x (fun _ => lam)
  have hn : Function.Injective nodes := by
    intro i j he
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (hx he)
    · exact (hl i he).elim
    · exact (hl j he.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hQeval (i : Fin m ⊕ Unit) : Q.eval (nodes i)=0 := by
    rcases i with i|i
    · change Q.eval (x i)=0
      have hf0 : f.eval (x i)=0 :=
        Lagrange.eval_nodal_at_node (v:=x) (Finset.mem_univ i)
      have hp0 : P.eval (x i)=x i/(x i-lam) := pole_at_node x hx lam i
      have hcancel : (x i-lam)*(x i/(x i-lam))=x i := by
        rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr (hl i))]
      simp only [Q,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,hf0,hp0,hcancel,sub_self,mul_zero,add_zero]
    · change Q.eval lam=0
      simp only [Q,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul,zero_sub,
        div_mul_cancel₀ _ hf,neg_add_cancel]
  have hcard : Q.natDegree < Fintype.card (Fin m ⊕ Unit) := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  have hzero : Q=0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hn hQeval hcard
  change (Polynomial.X-Polynomial.C lam)*P=
    Polynomial.X-Polynomial.C (lam/f.eval lam)*f
  apply sub_eq_zero.mp
  calc
    _ = Q := by dsimp only [Q]; ring
    _ = 0 := hzero

/-- Literal residual at a low node, including the five-node left chart. -/
theorem pole_residual {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℂ) (hx : Function.Injective x)
    (lam z : ℂ) (hl : ∀ i, x i ≠ lam) (hz : z ≠ lam) :
    let f := Lagrange.nodal Finset.univ x
    z/(z-lam)-(poleInterpolant x lam).eval z =
      lam*f.eval z/((z-lam)*f.eval lam) := by
  dsimp only
  let f := Lagrange.nodal Finset.univ x
  let P := poleInterpolant x lam
  have hf : f.eval lam ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl i)
  have H := congrArg (Polynomial.eval z) (pole_identity hm x hx lam hl)
  have he : (z-lam)*P.eval z=z-(lam/f.eval lam)*f.eval z := by
    simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C] using H
  change z/(z-lam)-P.eval z=lam*f.eval z/((z-lam)*f.eval lam)
  apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hz) hf)).mpr
  calc
    _ = ((z/(z-lam))*(z-lam)-(z-lam)*P.eval z)*f.eval lam := by ring
    _ = (z-(z-(lam/f.eval lam)*f.eval z))*f.eval lam := by
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz),he]
    _ = (lam/f.eval lam)*f.eval lam*f.eval z := by ring
    _ = lam*f.eval z := by rw [div_mul_cancel₀ _ hf]

/-- The free high-final coefficient of the left exponent range
-1,...,3. It is the coefficient of degree four after row scaling.
This is the original common factor -lambda/f(lambda). -/
theorem pole_top_five (x : Fin 5 → ℂ) (hx : Function.Injective x)
    (lam : ℂ) (hl : ∀ i, x i ≠ lam) :
    let f := Lagrange.nodal Finset.univ x
    (poleInterpolant x lam).coeff 4 = -(lam/f.eval lam) := by
  dsimp only
  let f := Lagrange.nodal Finset.univ x
  let P := poleInterpolant x lam
  have hfd : f.natDegree=5 := by simp [f]
  have hf5 : f.coeff 5=1 := by
    rw [← hfd]
    change f.leadingCoeff=1
    exact Lagrange.nodal_monic
  have hPd : P.natDegree ≤ 4 := pole_degree x hx lam
  have hp5 : P.coeff 5=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have H := congrArg (fun q : Polynomial ℂ => q.coeff 5)
    (pole_identity (by decide : 0 < 5) x hx lam hl)
  change (((Polynomial.X-Polynomial.C lam)*P).coeff 5)=
    (Polynomial.X-Polynomial.C (lam/f.eval lam)*f).coeff 5 at H
  rw [sub_mul,Polynomial.coeff_sub,Polynomial.coeff_X_mul P 4,
    Polynomial.coeff_C_mul,hp5,mul_zero,sub_zero,
    Polynomial.coeff_sub,Polynomial.coeff_C_mul,hf5,mul_one] at H
  have hx5 : (Polynomial.X : Polynomial ℂ).coeff 5=0 := by simp
  rw [hx5,zero_sub] at H
  exact H

/-- Preserve the existing right-chart interface, now using the same
general identity as the left chart. -/
noncomputable def highInterpolant (x : Fin 4 → ℂ) (lam : ℂ) :
    Polynomial ℂ := poleInterpolant x lam

theorem high_degree (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam : ℂ) : (highInterpolant x lam).natDegree ≤ 3 :=
  pole_degree x hx lam

theorem high_at_node (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam : ℂ) (i : Fin 4) :
    (highInterpolant x lam).eval (x i) = x i/(x i-lam) :=
  pole_at_node x hx lam i

theorem high_identity (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam : ℂ) (hl : ∀ i, x i ≠ lam) :
    let f := Lagrange.nodal Finset.univ x
    (Polynomial.X-Polynomial.C lam)*highInterpolant x lam =
      Polynomial.X-Polynomial.C (lam/f.eval lam)*f :=
  pole_identity (by decide : 0 < 4) x hx lam hl

theorem high_residual (x : Fin 4 → ℂ) (hx : Function.Injective x)
    (lam z : ℂ) (hl : ∀ i, x i ≠ lam) (hz : z ≠ lam) :
    let f := Lagrange.nodal Finset.univ x
    z/(z-lam)-(highInterpolant x lam).eval z =
      lam*f.eval z/((z-lam)*f.eval lam) :=
  pole_residual (by decide : 0 < 4) x hx lam z hl hz

#print axioms eval_fin_le
#print axioms pole_degree
#print axioms pole_at_node
#print axioms pole_identity
#print axioms pole_residual
#print axioms pole_top_five
#print axioms high_degree
#print axioms high_at_node
#print axioms high_identity
#print axioms high_residual
end ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation
