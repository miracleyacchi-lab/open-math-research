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

/-- Original f1228468 §2, W=1, d=0. The final coefficients of
all high polynomials are diagonal in the pole-weighted columns.
This is the exact inverse-chart calculation, including the
off-diagonal zeros needed for simultaneous prescription. -/
theorem inverse_pole_high_final
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0) (lam : ℂ)
    (hxl : ∀ b i,x b i ≠ lam) (c b : B) :
    let f := Lagrange.nodal Finset.univ (x b)
    (V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))) (highNode c 4) =
      if c=b then -(lam/f.eval lam) else 0 := by
  classical
  dsimp only
  let P := poleInterpolant (x b) lam
  let rhs : Nodes B L → ℂ := fun n => (nodes x z n-lam)⁻¹*
    chart x z beta n (highNode b 1)
  have hR (k : B) (i : Fin 5) : rhs (highNode k i)=
      (x k i)⁻¹*(if k=b then P.eval (x k i) else 0) := by
    by_cases hk : k=b
    · subst k
      rw [if_pos rfl,pole_at_node (x b) (hx b) lam i]
      change (x b i-lam)⁻¹*((1:ℂ)*(x b i)⁻¹*(x b i)^1)=
        (x b i)⁻¹*(x b i/(x b i-lam))
      simp only [pow_one,one_mul,div_eq_mul_inv]
      ring
    · rw [if_neg hk,mul_zero]
      change (x k i-lam)⁻¹*
        ((if b=k then (1:ℂ) else 0)*(x k i)⁻¹*(x k i)^1)=0
      simp [Ne.symm hk]
  obtain ⟨hH,_⟩ := inverse_coordinates x z beta V hV hx hx0 hz0 b P
    (pole_degree (x b) (hx b) lam) rhs hR
  change (V.mulVec rhs) (highNode c 4)=_
  rw [hH c 4]
  exact congrArg (fun a : ℂ => if c=b then a else 0)
    (pole_top_five (x b) (hx b) lam (hxl b))

/-- The high terminal exponent 3s=3 (stored index 4) is not
one of the prescribed moment columns. -/
theorem high_final_ne_col (b : B) (i : Input (lengths (B:=B) (L:=L))) :
    highNode b 4 ≠ colIndex lengths 1 i := by
  intro he
  rcases i with ⟨g,i⟩
  rcases g with c|l
  · have hi : i.val < 1 := i.isLt
    have hn : 4=3*i.val+1 :=
      congrArg (fun q : Nodes B L => q.2.val) he
    omega
  · exact Sum.noConfusion (congrArg Sigma.fst he)

/-- Actual left one-pole prescription at arbitrary fixed regular
nodes and weights. Only the high final F columns are changed in
low output rows. The four original moment prescriptions survive.
Stacked-rank admissibility for the chosen F is a separate open
condition, not claimed by this lemma. -/
theorem prescribe_single_pole
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0) (lam : ℂ) (hlam : lam ≠ 0)
    (hxl : ∀ b i,x b i ≠ lam)
    (M : Matrix L B ℂ) :
    ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
      (∀ o i,F o (colIndex lengths 1 i)=0) ∧
      (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
      (∀ o i,F o (rowIndex lengths 1 (low lengths i))=
        (if o=low lengths i then 1 else 0)) ∧
      (∀ o i,F o (rowIndex lengths 1 (high lengths i))=
        (if o=high lengths i then 1 else 0)) ∧
      ∀ l b, (F*V*diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹)*
        columns lengths 1 (nodes x z) (weights beta))
        ⟨.inr l,0⟩ ⟨.inl b,0⟩=M l b := by
  classical
  let a (b : B) := -(lam/(Lagrange.nodal Finset.univ (x b)).eval lam)
  have ha (b : B) : a b ≠ 0 := by
    have hf : (Lagrange.nodal Finset.univ (x b)).eval lam ≠ 0 := by
      apply Lagrange.eval_nodal_not_at_node
      intro i _
      exact Ne.symm (hxl b i)
    exact neg_ne_zero.mpr (div_ne_zero hlam hf)
  let W : Matrix (Nodes B L) (Input (lengths (B:=B) (L:=L))) ℂ :=
    V*diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹)*
      columns lengths 1 (nodes x z) (weights beta)
  have hW (c b : B) : W (highNode c 4) ⟨.inl b,0⟩=
      if c=b then a b else 0 := by
    change (V*diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹)*
      columns lengths 1 (nodes x z) (weights beta)) (highNode c 4) ⟨.inl b,0⟩=_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,columns,Matrix.submatrix_apply,id_eq]
    change (∑ n : Nodes B L,V (highNode c 4) n*(nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))=_
    simp_rw [mul_assoc]
    exact inverse_pole_high_final x z beta V hV hx hx0 hz0 lam hxl c b
  let E : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ :=
    fun o n => if rowIndex lengths 1 o=n then 1 else 0
  let H : Matrix B (Nodes B L) ℂ :=
    fun b n => if n=highNode b 4 then 1 else 0
  let C : Matrix (Output (lengths (B:=B) (L:=L))) B ℂ :=
    fun o b => match o.1 with
      | .inl _ => 0
      | .inr l => (M l b-(E*W) ⟨.inr l,0⟩ ⟨.inl b,0⟩)/a b
  let F := E+C*H
  have hHcol (b : B) (i : Input (lengths (B:=B) (L:=L))) :
      H b (colIndex lengths 1 i)=0 := if_neg (Ne.symm (high_final_ne_col b i))
  have hHone (b : B) (i : Input (lengths (B:=B) (L:=L))) :
      H b (oneIndex lengths 1 i)=0 := by
    apply if_neg
    intro he
    have hn : 3*i.2.val+2=4 :=
      congrArg (fun q : Nodes B L => q.2.val) he
    omega
  have hHrow (b : B) (o : Output (lengths (B:=B) (L:=L))) :
      H b (rowIndex lengths 1 o)=0 := by
    apply if_neg
    intro he
    have hn : 3*o.2.val=4 :=
      congrArg (fun q : Nodes B L => q.2.val) he
    omega
  have hfree (n : Nodes B L) (hn : ∀ b,H b n=0)
      (o : Output (lengths (B:=B) (L:=L))) : F o n=E o n := by
    simp only [F,Matrix.add_apply,Matrix.mul_apply,hn,mul_zero,
      Finset.sum_const_zero,add_zero]
  have hrow (o k : Output (lengths (B:=B) (L:=L))) :
      F o (rowIndex lengths 1 k)=(if o=k then 1 else 0) := by
    rw [hfree _ (fun b => hHrow b k) o]
    change (if rowIndex lengths 1 o=rowIndex lengths 1 k then 1 else 0)=_
    simp only [(row_injective lengths 1).eq_iff]
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro o i
    rw [hfree _ (fun b => hHcol b i) o]
    exact if_neg (row_ne_col lengths 1 o i)
  · intro o i
    rw [hfree _ (fun b => hHone b i) o]
    exact if_neg (row_ne_one lengths 1 o i)
  · intro o i
    exact hrow o (low lengths i)
  · intro o i
    exact hrow o (high lengths i)
  · have hHW (c b : B) : (H*W) c ⟨.inl b,0⟩=
        if c=b then a b else 0 := by
      rw [Matrix.mul_apply]
      change (∑ n : Nodes B L,(if n=highNode c 4 then 1 else 0)*
        W n ⟨.inl b,0⟩)=_
      rw [Finset.sum_eq_single (highNode c 4)]
      · simp only [if_pos rfl,one_mul,hW]
      · intro n _ hn
        simp [hn]
      · simp
    intro l b
    have hprod : (C*(H*W)) ⟨.inr l,0⟩ ⟨.inl b,0⟩=
        C ⟨.inr l,0⟩ b*a b := by
      rw [Matrix.mul_apply]
      simp only [hHW,mul_ite,mul_zero]
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    change (F*V*diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹)*
      columns lengths 1 (nodes x z) (weights beta))
        ⟨.inr l,0⟩ ⟨.inl b,0⟩=_
    have hF : F*V*diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹)*
        columns lengths 1 (nodes x z) (weights beta)=F*W := by
      simp only [W,Matrix.mul_assoc]
    rw [hF]
    change ((E+C*H)*W) ⟨.inr l,0⟩ ⟨.inl b,0⟩=_
    rw [Matrix.add_mul,Matrix.mul_assoc C H W,Matrix.add_apply,hprod]
    change (E*W) ⟨.inr l,0⟩ ⟨.inl b,0⟩+
      ((M l b-(E*W) ⟨.inr l,0⟩ ⟨.inl b,0⟩)/a b)*a b=_
    rw [div_mul_cancel₀ _ (ha b)]
    ring

end Chart

#print axioms high_action
#print axioms low_action
#print axioms chart_injective
#print axioms exists_inverse
#print axioms inverse_coordinates
#print axioms inverse_pole
#print axioms inverse_donor
#print axioms inverse_pole_high_final
#print axioms high_final_ne_col
#print axioms prescribe_single_pole
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
