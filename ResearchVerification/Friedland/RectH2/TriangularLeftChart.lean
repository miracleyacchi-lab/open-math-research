import ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation

/-! Original b96e7b69a4cd3aff6fc34dae67c5b17dea5b2ab0,
second-stage-kronecker-extra-label-repair/PROOF.md, actual left chart
and joint prescription; canonical unbalanced-chain paper §5.
The actual left exponent range is -1,...,3s. High groups have five
nodes, low groups two. Work with the literal weighted inverse, and
read the low free coefficients as evaluations at their own nodes.
This file identifies the coefficient data for the two poles and
the selected unowned label. The joint interpolation onto all free
F data and the admissibility open are separate obligations. -/
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart

open Matrix WeightedMoments TriangularPoleInterpolation Polynomial
open scoped BigOperators

variable {B L : Type}

def lengths : B ⊕ L → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
abbrev Nodes (B L : Type) := Index (lengths (B:=B) (L:=L)) 1

def highNode (b : B) (i : Fin 5) : Nodes B L := ⟨.inl b,i⟩
def lowNode (l : L) (i : Fin 2) : Nodes B L := ⟨.inr l,i⟩

def nodes (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ) :
    Nodes B L → ℂ
  | ⟨.inl b,i⟩ => x b i
  | ⟨.inr l,i⟩ => z l i

def weights [DecidableEq B] [DecidableEq L] (beta : B → L → Fin 2 → ℂ) :
    Nodes B L → B ⊕ L → ℂ
  | ⟨.inl b,_⟩,.inl c => if c=b then 1 else 0
  | ⟨.inl _,_⟩,.inr _ => 0
  | ⟨.inr l,i⟩,.inl b => beta b l i
  | ⟨.inr l,_⟩,.inr k => if k=l then 1 else 0

noncomputable def chart [DecidableEq B] [DecidableEq L]
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) : Matrix (Nodes B L) (Nodes B L) ℂ :=
  evaluation lengths 1 (nodes x z) (weights beta)

noncomputable def highValue (v : Nodes B L → ℂ) (b : B) (w : ℂ) : ℂ :=
  ∑ j : Fin 5,w^j.val*v (highNode b j)

noncomputable def lowValue (v : Nodes B L → ℂ) (l : L) (w : ℂ) : ℂ :=
  ∑ j : Fin 2,w^j.val*v (lowNode l j)

section Chart
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

theorem high_action (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (v : Nodes B L → ℂ) (b : B) (i : Fin 5) :
    (chart x z beta).mulVec v (highNode b i) =
      (x b i)⁻¹*highValue v b (x b i) := by
  classical
  change (∑ n : Nodes B L, chart x z beta (highNode b i) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ c : B,∑ j : Fin 5,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))+
    (∑ k : L,∑ j : Fin 2,0*(x b i)⁻¹*(x b i)^j.val*v (lowNode k j))=_
  have h : (∑ c : B,∑ j : Fin 5,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))=
    ∑ j : Fin 5,(x b i)⁻¹*(x b i)^j.val*v (highNode b j) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne
      simp [hne]
    · simp
  rw [h]
  simp only [zero_mul,Finset.sum_const_zero,add_zero,highValue,mul_assoc,Finset.mul_sum]

theorem low_action (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (v : Nodes B L → ℂ) (l : L) (i : Fin 2) :
    (chart x z beta).mulVec v (lowNode l i) =
      (z l i)⁻¹*((∑ b : B,beta b l i*highValue v b (z l i))+
        lowValue v l (z l i)) := by
  classical
  change (∑ n : Nodes B L, chart x z beta (lowNode l i) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ b : B,∑ j : Fin 5,beta b l i*(z l i)⁻¹*
      (z l i)^j.val*v (highNode b j))+
    (∑ k : L,∑ j : Fin 2,(if k=l then (1:ℂ) else 0)*(z l i)⁻¹*
      (z l i)^j.val*v (lowNode k j))=_
  have hlow : (∑ k : L,∑ j : Fin 2,(if k=l then (1:ℂ) else 0)*(z l i)⁻¹*
      (z l i)^j.val*v (lowNode k j))=(z l i)⁻¹*lowValue v l (z l i) := by
    rw [Finset.sum_eq_single l]
    · simp only [if_pos rfl,one_mul,lowValue,Finset.mul_sum,mul_assoc]
    · intro k _ hne
      simp [hne]
    · simp
  rw [hlow,mul_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [highValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Both diagonal blocks are Vandermonde matrices; extra high
weights in low rows do not affect injectivity of the full chart. -/
theorem chart_injective (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (hx : ∀ b,Function.Injective (x b)) (hz : ∀ l,Function.Injective (z l))
    (hx0 : ∀ b i,x b i ≠ 0) (hz0 : ∀ l i,z l i ≠ 0) :
    Function.Injective (chart x z beta).mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  have hH (b : B) : (fun j : Fin 5 => v (highNode b j))=0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hx b)
    intro i
    have H := congrFun hv (highNode b i)
    rw [high_action] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hx0 b i))
  have hhigh (b : B) (j : Fin 5) : v (highNode b j)=0 := congrFun (hH b) j
  have hL (l : L) : (fun j : Fin 2 => v (lowNode l j))=0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hz l)
    intro i
    have H := congrFun hv (lowNode l i)
    rw [low_action] at H
    simp only [highValue,hhigh,mul_zero,Finset.sum_const_zero,zero_add] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hz0 l i))
  funext n
  rcases n with ⟨b,i⟩
  rcases b with b|l
  · exact hhigh b i
  · exact congrFun (hL l) i

theorem exists_inverse (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (hx : ∀ b,Function.Injective (x b)) (hz : ∀ l,Function.Injective (z l))
    (hx0 : ∀ b i,x b i ≠ 0) (hz0 : ∀ l i,z l i ≠ 0) :
    ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,V*chart x z beta=1 := by
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (FiniteDeformation.transpose_surjective _ (chart_injective x z beta hx hz hx0 hz0))
  refine ⟨C.transpose,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
    using congrArg (fun M : Matrix (Nodes B L) (Nodes B L) ℂ => M.transpose) hC

/-- Solve the actual chart at one high polynomial. This reads the
same inverse both for a pole-weighted column and for a donor column.
The two low free coefficients are read in the evaluation basis. -/
theorem inverse_coordinates (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0)
    (b : B) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ 4)
    (rhs : Nodes B L → ℂ)
    (hR : ∀ c i,rhs (highNode c i) =
      (x c i)⁻¹*(if c=b then P.eval (x c i) else 0)) :
    (∀ c j,(V.mulVec rhs) (highNode c j)=
      if c=b then P.coeff j.val else 0) ∧
    (∀ l i,lowValue (V.mulVec rhs) l (z l i)=
      z l i*rhs (lowNode l i)-beta b l i*P.eval (z l i)) := by
  classical
  let v := V.mulVec rhs
  have hs : (chart x z beta).mulVec v=rhs := by
    change (chart x z beta).mulVec (V.mulVec rhs)=rhs
    rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hV,Matrix.one_mulVec]
  have heval (w : ℂ) :
      (∑ j : Fin 5,w^j.val*P.coeff j.val)=P.eval w := by
    simpa only [mul_comm] using eval_fin_le 5 P (by omega) w
  have hvalues (c : B) (i : Fin 5) :
      highValue v c (x c i)=if c=b then P.eval (x c i) else 0 := by
    apply mul_left_cancel₀ (inv_ne_zero (hx0 c i))
    rw [← high_action]
    exact (congrFun hs (highNode c i)).trans (hR c i)
  have hh (c : B) (j : Fin 5) : v (highNode c j)=
      if c=b then P.coeff j.val else 0 := by
    let u : Fin 5 → ℂ := fun j => if c=b then P.coeff j.val else 0
    have H : (fun j : Fin 5 => v (highNode c j)-u j)=0 := by
      apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hx c)
      intro i
      simp only [mul_sub,Finset.sum_sub_distrib,sub_eq_zero]
      change highValue v c (x c i)=∑ j : Fin 5,(x c i)^j.val*u j
      rw [hvalues]
      by_cases hc : c=b
      · simp only [u,if_pos hc,heval]
      · simp [u,hc]
    exact sub_eq_zero.mp (congrFun H j)
  have hv (c : B) (w : ℂ) :
      highValue v c w=if c=b then P.eval w else 0 := by
    unfold highValue
    simp only [hh]
    by_cases hc : c=b
    · simp only [if_pos hc,heval]
    · simp [hc]
  refine ⟨hh,?_⟩
  intro l i
  have H := congrFun hs (lowNode l i)
  rw [low_action] at H
  simp_rw [hv] at H
  have hsum : (∑ c : B,beta c l i*(if c=b then P.eval (z l i) else 0))=
      beta b l i*P.eval (z l i) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne
      simp [hne]
    · simp
  rw [hsum] at H
  have H' : beta b l i*P.eval (z l i)+lowValue v l (z l i)=
      z l i*rhs (lowNode l i) := by
    calc
      _ = z l i*((z l i)⁻¹*
          (beta b l i*P.eval (z l i)+lowValue v l (z l i))) := by
        rw [← mul_assoc,mul_inv_cancel₀ (hz0 l i),one_mul]
      _ = _ := by rw [H]
  change lowValue v l (z l i)=_
  calc
    _ = (beta b l i*P.eval (z l i)+lowValue v l (z l i))-
          beta b l i*P.eval (z l i) := by ring
    _ = _ := by rw [H']

/-- The pole column's high-final coefficient and both low evaluation
coefficients. These are the actual free data used by the original F. -/
theorem inverse_pole (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0) (lam : ℂ)
    (hxl : ∀ b i,x b i ≠ lam) (hzl : ∀ l i,z l i ≠ lam)
    (b : B) :
    let f := Lagrange.nodal Finset.univ (x b)
    let v := V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))
    v (highNode b 4)= -(lam/f.eval lam) ∧
      (∀ l i,lowValue v l (z l i)=
        beta b l i*(lam*f.eval (z l i)/((z l i-lam)*f.eval lam))) := by
  classical
  dsimp only
  let P := poleInterpolant (x b) lam
  let rhs : Nodes B L → ℂ := fun n => (nodes x z n-lam)⁻¹*
    chart x z beta n (highNode b 1)
  have hR (c : B) (i : Fin 5) : rhs (highNode c i)=
      (x c i)⁻¹*(if c=b then P.eval (x c i) else 0) := by
    by_cases hc : c=b
    · subst c
      rw [if_pos rfl,pole_at_node (x b) (hx b) lam i]
      change (x b i-lam)⁻¹*((1:ℂ)*(x b i)⁻¹*(x b i)^1)=
        (x b i)⁻¹*(x b i/(x b i-lam))
      simp only [pow_one,one_mul,div_eq_mul_inv]
      ring
    · rw [if_neg hc,mul_zero]
      change (x c i-lam)⁻¹*
        ((if b=c then (1:ℂ) else 0)*(x c i)⁻¹*(x c i)^1)=0
      simp [Ne.symm hc]
  obtain ⟨hH,hL⟩ := inverse_coordinates x z beta V hV hx hx0 hz0 b P
    (pole_degree (x b) (hx b) lam) rhs hR
  change (V.mulVec rhs) (highNode b 4)=_ ∧ _
  refine ⟨?_,?_⟩
  · have H := hH b 4
    simp only [if_pos rfl] at H
    exact H.trans (pole_top_five (x b) (hx b) lam (hxl b))
  · intro l i
    change lowValue (V.mulVec rhs) l (z l i)=_
    rw [hL]
    have hrow : rhs (lowNode l i)=beta b l i*(z l i-lam)⁻¹ := by
      change (z l i-lam)⁻¹*(beta b l i*(z l i)⁻¹*(z l i)^1)=_
      rw [pow_one,mul_assoc (beta b l i),inv_mul_cancel₀ (hz0 l i),mul_one]
      ring
    rw [hrow]
    calc
      _ = beta b l i*(z l i/(z l i-lam)-P.eval (z l i)) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [show z l i/(z l i-lam)-P.eval (z l i)=_ from
          pole_residual (by decide : 0 < 5) (x b) (hx b) lam
            (z l i) (hxl b) (hzl l i)]

/-- A selected unowned high node is a literal column of the same
inverse, not an independently prescribed direction. Its high and
low coordinates are the corresponding Lagrange coefficients. -/
theorem inverse_donor (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0) (b : B) (k : Fin 5) :
    let P := Polynomial.C (x b k)*Lagrange.basis Finset.univ (x b) k
    let v := V.mulVec (fun n => if n=highNode b k then 1 else 0)
    v (highNode b 4)=P.coeff 4 ∧
      (∀ l i,lowValue v l (z l i)= -(beta b l i*P.eval (z l i))) := by
  classical
  dsimp only
  let P := Polynomial.C (x b k)*Lagrange.basis Finset.univ (x b) k
  let rhs : Nodes B L → ℂ := fun n => if n=highNode b k then 1 else 0
  have hdeg : P.natDegree ≤ 4 := by
    unfold P
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,zero_add,Lagrange.natDegree_basis (hx b).injOn
      (Finset.mem_univ k)]
    simp
  have hR (c : B) (i : Fin 5) : rhs (highNode c i)=
      (x c i)⁻¹*(if c=b then P.eval (x c i) else 0) := by
    by_cases hc : c=b
    · subst c
      rw [if_pos rfl]
      by_cases hi : i=k
      · subst i
        simp [rhs,P,Lagrange.eval_basis_self (hx b).injOn (Finset.mem_univ k),
          hx0 b k]
      · have hne : highNode b i ≠ highNode b k := by
          intro H
          exact hi (Fin.ext (congrArg (fun q : Nodes B L => q.2.val) H))
        simp [rhs,P,hne,Lagrange.eval_basis_of_ne (Ne.symm hi) (Finset.mem_univ i)]
    · have hne : highNode c i ≠ highNode b k := by
        intro H
        exact hc (Sum.inl.inj (congrArg Sigma.fst H))
      simp [rhs,hne,hc]
  obtain ⟨hH,hL⟩ := inverse_coordinates x z beta V hV hx hx0 hz0 b P hdeg rhs hR
  change (V.mulVec rhs) (highNode b 4)=P.coeff 4 ∧ _
  refine ⟨by simpa only [if_pos rfl] using hH b 4,?_⟩
  intro l i
  change lowValue (V.mulVec rhs) l (z l i)=_
  rw [hL]
  have hzero : rhs (lowNode l i)=0 := by
    have hne : lowNode l i ≠ highNode b k := by
      intro H
      exact Sum.noConfusion (congrArg Sigma.fst H)
    simp [rhs,hne]
  rw [hzero,mul_zero,zero_sub]

end Chart

#print axioms high_action
#print axioms low_action
#print axioms chart_injective
#print axioms exists_inverse
#print axioms inverse_coordinates
#print axioms inverse_pole
#print axioms inverse_donor
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
