import ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation
import ResearchVerification.Friedland.RectH2.LeftRankOpen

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

abbrev lengths : B ⊕ L → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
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
    · simp only [ite_true,one_mul,lowValue,Finset.mul_sum,mul_assoc]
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
      change (x b i-lam)⁻¹*((if b=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^1)=
        (x b i)⁻¹*(x b i/(x b i-lam))
      simp only [ite_true,pow_one,one_mul,div_eq_mul_inv]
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
    simp only [ite_true] at H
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
theorem inverse_donor_all (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0) (b : B) (k : Fin 5) :
    let P := Polynomial.C (x b k)*Lagrange.basis Finset.univ (x b) k
    let v := V.mulVec (fun n => if n=highNode b k then 1 else 0)
    (∀ c,v (highNode c 4)=if c=b then P.coeff 4 else 0) ∧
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
      · have hne : highNode (L:=L) b i ≠ highNode b k := by
          intro H
          exact hi (Fin.ext (congrArg (fun q : Nodes B L => q.2.val) H))
        simp [rhs,P,hne,Lagrange.eval_basis_of_ne (Ne.symm hi) (Finset.mem_univ i)]
    · have hne : highNode (L:=L) c i ≠ highNode b k := by
        intro H
        exact hc (Sum.inl.inj (congrArg (fun n : Nodes B L => n.1) H))
      simp [rhs,hne,hc]
  obtain ⟨hH,hL⟩ := inverse_coordinates x z beta V hV hx hx0 hz0 b P hdeg rhs hR
  refine ⟨fun c => hH c 4,?_⟩
  intro l i
  change lowValue (V.mulVec rhs) l (z l i)=_
  rw [hL]
  have hzero : rhs (lowNode l i)=0 := by
    have hne : lowNode l i ≠ highNode b k := by
      intro H
      have he : (Sum.inr l : B ⊕ L)=Sum.inl b :=
        congrArg (fun n : Nodes B L => n.1) H
      cases he
    simp [rhs,hne]
  rw [hzero,mul_zero,zero_sub]

theorem inverse_donor (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0) (b : B) (k : Fin 5) :
    let P := Polynomial.C (x b k)*Lagrange.basis Finset.univ (x b) k
    let v := V.mulVec (fun n => if n=highNode b k then 1 else 0)
    v (highNode b 4)=P.coeff 4 ∧
      (∀ l i,lowValue v l (z l i)= -(beta b l i*P.eval (z l i))) := by

  dsimp only
  obtain ⟨hH,hL⟩ := inverse_donor_all x z beta V hV hx hx0 hz0 b k
  exact ⟨by simpa only [ite_true] using hH b,hL⟩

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
      change (x b i-lam)⁻¹*((if b=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^1)=
        (x b i)⁻¹*(x b i/(x b i-lam))
      simp only [ite_true,pow_one,one_mul,div_eq_mul_inv]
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

/-- Both pole and donor columns use the same normalized free-coordinate
response. The donor is an actual column of V at one unowned high
node, and not a freely assigned inverse entry. -/
theorem normalized_donor_data
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i≠0)
    (hz0 : ∀ l i,z l i≠0) (b : B) (k : Fin 5)
    (hd : ∀ l i,z l i≠x b k) :
    let f := Lagrange.nodal Finset.univ (x b)
    let a := x b k*Lagrange.nodalWeight Finset.univ (x b) k
    let v := V.mulVec (fun n => if n=highNode b k then 1 else 0)
    a≠0 ∧ (∀ c,v (highNode c 4)=if c=b then a else 0) ∧
      (∀ l i,lowValue v l (z l i)=
        a*(-(beta b l i*f.eval (z l i)))*(z l i-x b k)⁻¹) := by
  classical
  dsimp only
  let P := Polynomial.C (x b k)*Lagrange.basis Finset.univ (x b) k
  let f := Lagrange.nodal Finset.univ (x b)
  let a := x b k*Lagrange.nodalWeight Finset.univ (x b) k
  let v := V.mulVec (fun n => if n=highNode b k then 1 else 0)
  have ha : a≠0 := mul_ne_zero (hx0 b k)
    (Lagrange.nodalWeight_ne_zero (hx b).injOn (Finset.mem_univ k))
  have hdeg : (Lagrange.basis Finset.univ (x b) k).natDegree=4 := by
    rw [Lagrange.natDegree_basis (hx b).injOn (Finset.mem_univ k)]
    decide
  have hcoeff : P.coeff 4=a := by
    unfold P a
    rw [Polynomial.coeff_C_mul,← hdeg]
    change x b k*(Lagrange.basis Finset.univ (x b) k).leadingCoeff=_
    rw [Lagrange.leadingCoeff_basis (hx b).injOn (Finset.mem_univ k),
      Lagrange.nodalWeight,Finset.prod_inv_distrib]
  obtain ⟨hH,hL⟩ := inverse_donor_all x z beta V hV hx hx0 hz0 b k
  change a≠0 ∧ (∀ c,v (highNode c 4)=if c=b then a else 0) ∧ _
  refine ⟨ha,?_,?_⟩
  · intro c
    have he := hH c
    change v (highNode c 4)=if c=b then P.coeff 4 else 0 at he
    rwa [hcoeff] at he
  · intro l i
    have he := hL l i
    change lowValue v l (z l i)= -(beta b l i*P.eval (z l i)) at he
    rw [he]
    unfold P
    rw [Polynomial.eval_mul,Polynomial.eval_C,
      Lagrange.eval_basis_not_at_node (Finset.mem_univ k) (hd l i)]
    ring

/-- The actual two-pole columns have exactly the same normalized
low-node residues as the donor column, with the pole in place of
the donor node. The common scaling factor is nonzero. -/
theorem normalized_pole_data
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i≠0)
    (hz0 : ∀ l i,z l i≠0) (lam : ℂ) (hlam : lam≠0)
    (hxl : ∀ b i,x b i≠lam) (hzl : ∀ l i,z l i≠lam) (b : B) :
    let f := Lagrange.nodal Finset.univ (x b)
    let a := -(lam/f.eval lam)
    let v := V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))
    a≠0 ∧ (∀ c,v (highNode c 4)=if c=b then a else 0) ∧
      (∀ l i,lowValue v l (z l i)=
        a*(-(beta b l i*f.eval (z l i)))*(z l i-lam)⁻¹) := by
  classical
  dsimp only
  let f := Lagrange.nodal Finset.univ (x b)
  let a := -(lam/f.eval lam)
  have hf : f.eval lam≠0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hxl b i)
  refine ⟨neg_ne_zero.mpr (div_ne_zero hlam hf),?_,?_⟩
  · intro c
    exact inverse_pole_high_final x z beta V hV hx hx0 hz0 lam hxl c b
  · intro l i
    rw [(inverse_pole x z beta V hV hx hx0 hz0 lam hxl hzl b).2 l i]
    change beta b l i*(lam*f.eval (z l i)/((z l i-lam)*f.eval lam))=
      a*(-(beta b l i*f.eval (z l i)))*(z l i-lam)⁻¹
    simp only [a,div_eq_mul_inv,_root_.mul_inv_rev]
    ring

/-- A row of the freely prescribable left map, expressed using the
two evaluations of each low polynomial. This reads actual inverse
coordinates. The residue formula follows for every normalized
pole or donor column with the common high group b. -/
noncomputable def freeCoordinateRead (z : L → Fin 2 → ℂ)
    (a : B → ℂ) (c : L → Fin 2 → ℂ) (v : Nodes B L → ℂ) : ℂ :=
  (∑ b : B,a b*v (highNode b 4))+
    ∑ l : L,∑ i : Fin 2,c l i*lowValue v l (z l i)

omit [DecidableEq L] in
theorem freeCoordinateRead_normalized
    (z : L → Fin 2 → ℂ) (a : B → ℂ) (c : L → Fin 2 → ℂ)
    (v : Nodes B L → ℂ) (b : B) (scale lam : ℂ)
    (q : L → Fin 2 → ℂ)
    (hH : ∀ k,v (highNode k 4)=if k=b then scale else 0)
    (hL : ∀ l i,lowValue v l (z l i)=scale*q l i*(z l i-lam)⁻¹) :
    freeCoordinateRead z a c v =
      scale*(a b+∑ l : L,∑ i : Fin 2,c l i*q l i*(z l i-lam)⁻¹) := by
  classical
  unfold freeCoordinateRead
  simp only [hH,hL,mul_ite,mul_zero]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      ring
  · intro k _ hk
    simp [hk]
  · simp

section JointNormalized
variable {S T : B → Type}
  [∀ b,Fintype (S b)] [∀ b,Fintype (T b)]

omit [DecidableEq B] [DecidableEq L] [Fintype B] [Fintype L] in
/-- The original assignment of one or two marked nodes per high
group. Each normalized residue is one on its allocated slot and
zero off that group's slots. All beta entries are chosen on the
same triangular evaluation chart. -/
theorem exists_allocated_beta
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (e : (Sigma S) ↪ (L × Fin 2))
    (hxz : ∀ b k l i,x b k≠z l i) :
    ∃ beta : B → L → Fin 2 → ℂ,
      (∀ b (i : S b),
        let u := e ⟨b,i⟩;
        -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval
          (z u.1 u.2))=1) ∧
      (∀ b l i,(∀ k : S b,e ⟨b,k⟩≠(l,i)) →
        -(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i))=0) := by
  classical
  let f (b : B) := Lagrange.nodal Finset.univ (x b)
  have hf (b : B) (l : L) (i : Fin 2) : (f b).eval (z l i)≠0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro k _
    exact Ne.symm (hxz b k l i)
  let beta (b : B) (l : L) (i : Fin 2) : ℂ :=
    if ∃ k : S b,e ⟨b,k⟩=(l,i) then -((f b).eval (z l i))⁻¹ else 0
  refine ⟨beta,?_,?_⟩
  · intro b i
    let u := e ⟨b,i⟩;
    change -(beta b u.1 u.2*(f b).eval (z u.1 u.2))=1
    have he : ∃ k : S b,e ⟨b,k⟩=(u.1,u.2) := ⟨i,rfl⟩
    rw [show beta b u.1 u.2=-((f b).eval (z u.1 u.2))⁻¹ from if_pos he,
      neg_mul,neg_neg,inv_mul_cancel₀ (hf b u.1 u.2)]
  · intro b l i h
    have he : ¬ ∃ k : S b,e ⟨b,k⟩=(l,i) := fun ⟨k,hk⟩ => h k hk
    rw [show beta b l i=0 from if_neg he,zero_mul,neg_zero]

omit [DecidableEq L] in
/-- Prescribe all normalized actual inverse columns simultaneously,
with one common free-coordinate row. The family of columns may
contain the two pole vectors or the actual donor vectors; their
normalization identities were proved in the preceding lemmas. -/
theorem joint_normalized_read
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (e : (Sigma S) ↪ (L × Fin 2))
    (hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2))
    (lam : ∀ b,T b → ℂ) (hl : ∀ b,Function.Injective (lam b))
    (hne : ∀ b i j,z (e ⟨b,i⟩).1 (e ⟨b,i⟩).2≠lam b j)
    (hc : ∀ b,Fintype.card (T b)=1+Fintype.card (S b))
    (hq : ∀ b (i : S b),
      let u := e ⟨b,i⟩;
      -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval
        (z u.1 u.2))=1)
    (hzq : ∀ b l i,(∀ k : S b,e ⟨b,k⟩≠(l,i)) →
      -(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i))=0)
    (v : ∀ b,T b → Nodes B L → ℂ)
    (scale : ∀ b,T b → ℂ) (hscale : ∀ b j,scale b j≠0)
    (hH : ∀ b j k,v b j (highNode k 4)=if k=b then scale b j else 0)
    (hL : ∀ b j l i,lowValue (v b j) l (z l i)=
      scale b j*(-(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval
        (z l i)))*(z l i-lam b j)⁻¹)
    (target : ∀ b,T b → ℂ) :
    ∃ a : B → ℂ,∃ c : L → Fin 2 → ℂ,
      ∀ b j,freeCoordinateRead z a c (v b j)=target b j := by
  classical
  let q (b : B) (u : L × Fin 2) :=
    -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval (z u.1 u.2))
  obtain ⟨a,c,h⟩ := PoleInterpolation.allocated_interpolation e
    (fun u : L × Fin 2 => z u.1 u.2) hz lam hl hne hc q hq
    (fun b u hu => hzq b u.1 u.2 hu)
    (fun b j => target b j/scale b j)
  refine ⟨a,fun l i => c (l,i),?_⟩
  intro b j
  rw [freeCoordinateRead_normalized z a (fun l i => c (l,i))
    (v b j) b (scale b j) (lam b j)
    (fun l i => q b (l,i)) (hH b j) (hL b j)]
  have he := h b j
  rw [Fintype.sum_prod_type] at he
  rw [he,mul_div_cancel₀ _ (hscale b j)]

/-- Convert low evaluations back to the actual coefficient columns
of the free row. No additional independent inverse entries appear. -/
noncomputable def freeRow (z : L → Fin 2 → ℂ)
    (a : B → ℂ) (c : L → Fin 2 → ℂ) : Nodes B L → ℂ
  | ⟨.inl b,j⟩ => if j.val=4 then a b else 0
  | ⟨.inr l,j⟩ => ∑ i : Fin 2,c l i*(z l i)^j.val

omit [DecidableEq B] [DecidableEq L] in
theorem freeRow_reads (z : L → Fin 2 → ℂ)
    (a : B → ℂ) (c : L → Fin 2 → ℂ) (v : Nodes B L → ℂ) :
    (∑ n : Nodes B L,freeRow z a c n*v n)=freeCoordinateRead z a c v := by
  classical
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change ((∑ b : B,∑ j : Fin 5,(if j.val=4 then a b else 0)*v (highNode b j))+
    (∑ l : L,∑ j : Fin 2,(∑ i : Fin 2,c l i*(z l i)^j.val)*v (lowNode l j)))=_
  unfold freeCoordinateRead
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (4:Fin 5)]
    · rfl
    · intro i _ hi
      have hval : i.val≠4 := fun he => hi (Fin.ext he)
      simp [hval]
    · simp
  · apply Finset.sum_congr rfl
    intro l _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold lowValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [DecidableEq B] [DecidableEq L] [∀ b,Fintype (T b)] in
/-- Assemble all selected free rows into the original projection
matrix. The high rows and the prescribed high coefficient columns
are unchanged; both low coefficient columns remain free. -/
theorem projection_of_readers
    (z : L → Fin 2 → ℂ)
    (v : ∀ b,T b → Nodes B L → ℂ)
    (target : L → ∀ b,T b → ℂ)
    (E : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ)
    (hread : ∀ l : L,∃ a : B → ℂ,∃ c : L → Fin 2 → ℂ,
      ∀ b j,freeCoordinateRead z a c (v b j)=
        target l b j-(E.mulVec (v b j)) ⟨.inr l,0⟩) :
    ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
      (∀ o b (k : Fin 5),k.val≠4 → F o (highNode b k)=E o (highNode b k)) ∧
      (∀ b (k : Fin 2) n,F ⟨.inl b,k⟩ n=E ⟨.inl b,k⟩ n) ∧
      (∀ l b j,(F.mulVec (v b j)) ⟨.inr l,0⟩=target l b j) := by
  classical
  choose a c hr using hread
  let C : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ :=
    fun o n => match o.1 with
      | .inl _ => 0
      | .inr l => freeRow z (a l) (c l) n
  let F := E+C
  refine ⟨F,?_,?_,?_⟩
  · rintro ⟨g,i⟩ b k hk
    rcases g with g|g
    · change E _ _ + (0:ℂ) = _
      exact add_zero _
    · change E _ _ + (if k.val = 4 then a g b else 0) = _
      rw [if_neg hk,add_zero]
  · intro b k n
    change E _ _ + (0:ℂ) = _
    exact add_zero _
  · intro l b j
    change ((E+C).mulVec (v b j)) ⟨.inr l,0⟩=_
    rw [Matrix.add_mulVec]
    change (E.mulVec (v b j)) ⟨.inr l,0⟩+
      (∑ n : Nodes B L,freeRow z (a l) (c l) n*v b j n)=_
    rw [freeRow_reads,hr l b j]
    ring

/-- The original four moment conditions and arbitrary prescribed
values hold simultaneously on one actual free projection.
This removes the affine offset of the fixed row selector; the
joint rank-open condition is a separate next step. -/
theorem joint_prescribed_projection
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (e : (Sigma S) ↪ (L × Fin 2))
    (hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2))
    (lam : ∀ b,T b → ℂ) (hl : ∀ b,Function.Injective (lam b))
    (hne : ∀ b i j,z (e ⟨b,i⟩).1 (e ⟨b,i⟩).2≠lam b j)
    (hc : ∀ b,Fintype.card (T b)=1+Fintype.card (S b))
    (hq : ∀ b (i : S b),
      let u := e ⟨b,i⟩;
      -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval
        (z u.1 u.2))=1)
    (hzq : ∀ b l i,(∀ k : S b,e ⟨b,k⟩≠(l,i)) →
      -(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i))=0)
    (v : ∀ b,T b → Nodes B L → ℂ)
    (scale : ∀ b,T b → ℂ) (hscale : ∀ b j,scale b j≠0)
    (hH : ∀ b j k,v b j (highNode k 4)=if k=b then scale b j else 0)
    (hL : ∀ b j l i,lowValue (v b j) l (z l i)=
      scale b j*(-(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval
        (z l i)))*(z l i-lam b j)⁻¹)
    (target : L → ∀ b,T b → ℂ) :
    ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
      (∀ o i,F o (colIndex lengths 1 i)=0) ∧
      (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
      (∀ o i,F o (rowIndex lengths 1 (low lengths i))=
        (if o=low lengths i then 1 else 0)) ∧
      (∀ o i,F o (rowIndex lengths 1 (high lengths i))=
        (if o=high lengths i then 1 else 0)) ∧
      (∀ l b j,(F.mulVec (v b j)) ⟨.inr l,0⟩=target l b j) := by
  classical
  let E : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ :=
    fun o n => if rowIndex lengths 1 o=n then 1 else 0
  have hread (l : L) : ∃ a : B → ℂ,∃ c : L → Fin 2 → ℂ,
      ∀ b j,freeCoordinateRead z a c (v b j)=
        target l b j-(E.mulVec (v b j)) ⟨.inr l,0⟩ :=
    joint_normalized_read x z beta e hz lam hl hne hc hq hzq
      v scale hscale hH hL (fun b j => target l b j-(E.mulVec (v b j)) ⟨.inr l,0⟩)
  obtain ⟨F,hfix,_,hvals⟩ := projection_of_readers z v target E hread
  have hrow (o : Output (lengths (B:=B) (L:=L))) (b : B) (k : Fin 2) :
      F o (rowIndex lengths 1 ⟨.inl b,k⟩)=
        (if o=⟨.inl b,k⟩ then 1 else 0) := by
    let j : Fin 5 := ⟨3*k.val,by have hk := k.isLt; omega⟩
    have hn : rowIndex lengths 1 ⟨.inl b,k⟩=highNode (L:=L) b j := rfl
    have hj : j.val≠4 := by
      change 3*k.val≠4
      omega
    rw [hn,hfix o b j hj,← hn]
    change (if rowIndex lengths 1 o=rowIndex lengths 1 ⟨.inl b,k⟩ then 1 else 0)=_
    simp only [(row_injective lengths 1).eq_iff]
  refine ⟨F,?_,?_,?_,?_,hvals⟩
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · let k : Fin 5 := ⟨3*i.val+1,by have hi : i.val<1 := i.isLt; omega⟩
      have hk : k.val≠4 := by
        change 3*i.val+1≠4
        have hi : i.val<1 := i.isLt
        omega
      have he : colIndex lengths 1 ⟨.inl b,i⟩=highNode (L:=L) b k := rfl
      rw [he,hfix o b k hk,← he]
      exact if_neg (row_ne_col lengths 1 o ⟨.inl b,i⟩)
    · exact Fin.elim0 i
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · let k : Fin 5 := ⟨3*i.val+2,by have hi : i.val<1 := i.isLt; omega⟩
      have hk : k.val≠4 := by
        change 3*i.val+2≠4
        omega
      have he : oneIndex lengths 1 ⟨.inl b,i⟩=highNode (L:=L) b k := rfl
      rw [he,hfix o b k hk,← he]
      exact if_neg (row_ne_one lengths 1 o ⟨.inl b,i⟩)
    · exact Fin.elim0 i
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · exact hrow o b ⟨i.val,by have hi : i.val<1 := i.isLt; omega⟩
    · exact Fin.elim0 i
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · exact hrow o b ⟨i.val+1,by have hi : i.val<1 := i.isLt; omega⟩
    · exact Fin.elim0 i

end JointNormalized

omit [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L] in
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
  · exact Fin.elim0 (show Fin 0 from i)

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
        ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩=M l b := by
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
  have hW (c b : B) : W (highNode c 4) ⟨.inl b,(0 : Fin 1)⟩=
      if c=b then a b else 0 := by
    change (V*diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹)*
      columns lengths 1 (nodes x z) (weights beta)) (highNode c 4) ⟨.inl b,(0 : Fin 1)⟩=_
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
      | .inr l => (M l b-(E*W) ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩)/a b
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
  · have hHW (c b : B) : (H*W) c ⟨.inl b,(0 : Fin 1)⟩=
        if c=b then a b else 0 := by
      rw [Matrix.mul_apply]
      change (∑ n : Nodes B L,(if n=highNode c 4 then 1 else 0)*
        W n ⟨.inl b,(0 : Fin 1)⟩)=_
      rw [Finset.sum_eq_single (highNode c 4)]
      · simp only [ite_true,one_mul,hW]
      · intro n _ hn
        simp [hn]
      · simp
    intro l b
    have hprod : (C*(H*W)) ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩=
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
        ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩=_
    have hF : F*V*diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹)*
        columns lengths 1 (nodes x z) (weights beta)=F*W := by
      simp only [W,Matrix.mul_assoc]
    rw [hF]
    change ((E+C*H)*W) ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩=_
    rw [Matrix.add_mul,Matrix.mul_assoc C H W,Matrix.add_apply,hprod]
    change (E*W) ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩+
      ((M l b-(E*W) ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩)/a b)*a b=_
    rw [div_mul_cancel₀ _ (ha b)]
    ring

end Chart

section FixedRepairOpen
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

abbrev Params (B L : Type) := Nodes B L × (B ⊕ L)
local notation "N" => Nodes B L
local notation "O" => Output (lengths (B:=B) (L:=L))
local notation "R" => MvPolynomial (Params B L) ℂ

/-- The row and terminal selectors used by the original single-pole
prescription. All are constant matrices on the original weight space. -/
def lowRow (l : L) : O := ⟨.inr l,⟨0,by change 0<1; decide⟩⟩

noncomputable def selectorPoly : Matrix O N R :=
  fun o n => if rowIndex lengths 1 o=n then 1 else 0

noncomputable def insertLow : Matrix O L R :=
  fun o l => if o=lowRow (B:=B) l then 1 else 0

noncomputable def highTerminal : Matrix B N R :=
  fun b n => if n=highNode b 4 then 1 else 0

noncomputable def evalPoly (x : N → ℂ) : Matrix N N R :=
  fun i j => MvPolynomial.X (i,j.1) *
    MvPolynomial.C ((x i)⁻¹*(x i)^j.2.val)

omit [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L] in
theorem eval_evalPoly (x : N → ℂ) (a : Params B L → ℂ) :
    (evalPoly x).map (MvPolynomial.eval a)=
      evaluation lengths 1 x (fun i g => a (i,g)) := by
  ext i j
  simp only [Matrix.map_apply,evalPoly,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_C,evaluation]
  ring

theorem low_insert_inverse :
    (insertLow (B:=B) (L:=L)).transpose*insertLow (B:=B) (L:=L)=1 := by
  classical
  ext l k : 1
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ o : O,(if o=lowRow (B:=B) l then (1:R) else 0)*
      (if o=lowRow (B:=B) k then 1 else 0))=_
  rw [Finset.sum_eq_single (lowRow (B:=B) l)]
  · have h : lowRow (B:=B) l=lowRow (B:=B) k ↔ l=k := by
      constructor
      · intro he
        exact Sum.inr.inj (congrArg (fun q : O => q.1) he)
      · rintro rfl
        rfl
    simp [h]
  · intro o _ ho
    simp [ho]
  · simp

/-- At disjoint weights the selected high-terminal pole block
is diagonal, with nonzero diagonal entries. The actual inverse
formula is used here, rather than assigning these entries freely. -/
theorem support_pole_block
    (x : N → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (lam : ℂ) (hlam : lam≠0) (hl : ∀ n,x n≠lam)
    (V : Matrix N N ℂ)
    (hV : V*evaluation lengths 1 x
      (EvaluationChart.supportWeights lengths 1 (Equiv.refl N))=1) :
    ∃ a : B → ℂ, (∀ b,a b≠0) ∧
      ∀ c b, (V*diagonal (fun n => (x n-lam)⁻¹)*
        (evaluation lengths 1 x
          (EvaluationChart.supportWeights lengths 1 (Equiv.refl N))).submatrix
          id (fun b : B => highNode b 1)) (highNode c 4) b=
        if c=b then a b else 0 := by
  classical
  let X (b : B) (i : Fin 5) := x (highNode b i)
  let Z (l : L) (i : Fin 2) := x (lowNode l i)
  let beta : B → L → Fin 2 → ℂ := fun _ _ _ => 0
  have hnodes : nodes X Z=x := by
    funext n
    rcases n with ⟨g,i⟩
    rcases g with g|g <;> rfl
  have hweights : weights beta=
      EvaluationChart.supportWeights lengths 1 (Equiv.refl N) := by
    funext n g
    rcases n with ⟨h,i⟩
    rcases h with h|h <;> rcases g with g|g <;>
      simp [weights,beta,EvaluationChart.supportWeights,eq_comm]
  have hV' : V*chart X Z beta=1 := by
    rw [chart,hnodes,hweights]
    exact hV
  have hX (b : B) : Function.Injective (X b) := by
    intro i j he
    exact Fin.ext (congrArg (fun q : N => q.2.val) (hx he))
  let a (b : B) := -(lam/(Lagrange.nodal Finset.univ (X b)).eval lam)
  have ha (b : B) : a b≠0 := by
    apply neg_ne_zero.mpr
    apply div_ne_zero hlam
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl (highNode b i))
  refine ⟨a,ha,?_⟩
  intro c b
  have h := inverse_pole_high_final X Z beta V hV' hX
    (fun b i => hn (highNode b i)) (fun l i => hn (lowNode l i))
    lam (fun b i => hl (highNode b i)) c b
  change (V.mulVec (fun n => (nodes X Z n-lam)⁻¹*
    chart X Z beta n (highNode b 1))) (highNode c 4)=_ at h
  rw [hnodes,chart,hnodes,hweights] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.submatrix_apply,id_eq]
  simp_rw [mul_assoc]
  exact h

/-- Actual left single-pole prescription on a nonempty open of ALL
the original independent weights, with the desired repair matrix
fixed before choosing those weights. This is the open needed for
the Hall--Rado scalar tests; the same nodes are used throughout. -/
theorem exists_fixed_single_pole_open
    (x : N → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (lam : ℂ) (hlam : lam≠0) (hl : ∀ n,x n≠lam)
    (M : Matrix L B ℂ) :
    ∃ Q : R,Q≠0 ∧ ∀ a : Params B L → ℂ,MvPolynomial.eval a Q≠0 →
      ∃ V : Matrix N N ℂ, ∃ F : Matrix O N ℂ,
        V*evaluation lengths 1 x (fun i g => a (i,g))=1 ∧
        (∀ o n, (∀ l,o≠lowRow (B:=B) l) ∨
          (∀ b,n≠highNode b 4) →
          F o n=if rowIndex lengths 1 o=n then 1 else 0) ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
          2*Fintype.card O ∧
        ∀ l b, (F*V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b : B => highNode b 1)) (lowRow (B:=B) l) b=M l b := by
  classical
  let E := evalPoly x
  let S : Matrix O N R := selectorPoly
  let J : Matrix O L R := insertLow
  let T := J.transpose
  let H : Matrix B N R := highTerminal
  let D : Matrix N N R :=
    diagonal (fun n => MvPolynomial.C ((x n-lam)⁻¹))
  let C := E.submatrix id (fun b : B => highNode b 1)
  let W := E.adjugate*D*C
  let Mp : Matrix L B R := M.map MvPolynomial.C
  let K := H*W
  let Fnum := LeftRankOpen.repairNumerator S J T H W Mp E.det
  let a₀ : Params B L → ℂ := fun q =>
    EvaluationChart.supportWeights lengths 1 (Equiv.refl N) q.1 q.2
  obtain ⟨V₀,hV₀⟩ := EvaluationChart.support_left_inverse lengths 1
    (Equiv.refl N) x hx hn
  have hE₀ : V₀*E.map (MvPolynomial.eval a₀)=1 := by
    rw [show E=evalPoly x from rfl,eval_evalPoly]
    exact hV₀
  have hd₀ : MvPolynomial.eval a₀ E.det≠0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hE₀
  have hW (a : Params B L → ℂ) (V : Matrix N N ℂ)
      (hV : V*E.map (MvPolynomial.eval a)=1) :
      W.map (MvPolynomial.eval a)=MvPolynomial.eval a E.det •
        (V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b : B => highNode b 1)) := by
    have hadj : E.adjugate.map (MvPolynomial.eval a)=
        MvPolynomial.eval a E.det • V := by
      have hEV : E.map (MvPolynomial.eval a)*V=1 := mul_eq_one_comm.mp hV
      have hm := (MvPolynomial.eval a).map_adjugate E
      simp only [RingHom.mapMatrix_apply] at hm
      rw [hm]
      have hd : MvPolynomial.eval a E.det=(E.map (MvPolynomial.eval a)).det := by
        rw [RingHom.map_det,RingHom.mapMatrix_apply]
      rw [hd]
      calc
        _ = (E.map (MvPolynomial.eval a)).adjugate*
            (E.map (MvPolynomial.eval a)*V) := by rw [hEV,Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,
            Matrix.smul_mul,Matrix.one_mul]
    have hD : D.map (MvPolynomial.eval a)=diagonal (fun n => (x n-lam)⁻¹) := by
      ext i j
      by_cases he : i=j <;> simp [D,he]
    have hC : C.map (MvPolynomial.eval a)=
        (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b : B => highNode b 1) := by
      ext i b
      exact congrArg (fun A : Matrix N N ℂ => A i (highNode b 1)) (eval_evalPoly x a)
    rw [show W=E.adjugate*D*C from rfl,Matrix.map_mul,Matrix.map_mul,
      hadj,hD,hC,Matrix.smul_mul,Matrix.smul_mul]
  obtain ⟨v,hv,hblock⟩ := support_pole_block x hx hn lam hlam hl V₀ hV₀
  have hkmap : K.map (MvPolynomial.eval a₀)=
      diagonal (fun b => MvPolynomial.eval a₀ E.det*v b) := by
    rw [show K=H*W from rfl,Matrix.map_mul,hW a₀ V₀ hE₀,Matrix.mul_smul]
    ext c b
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    simp only [Matrix.map_apply]
    have hsel : (∑ n : N, MvPolynomial.eval a₀ (H c n)*
        (V₀*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a₀ (i,g))).submatrix
          id (fun b : B => highNode b 1)) n b)=
        (V₀*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a₀ (i,g))).submatrix
          id (fun b : B => highNode b 1)) (highNode c 4) b := by
      rw [Finset.sum_eq_single (highNode c 4)]
      · simp [H,highTerminal]
      · intro n _ hne
        simp [H,highTerminal,hne]
      · simp
    rw [hsel,hblock]
    by_cases h : c=b <;> simp [h]
  have hk₀ : MvPolynomial.eval a₀ K.det≠0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hkmap,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun b _ => mul_ne_zero hd₀ (hv b))
  have hTJ : T*J=1 := low_insert_inverse
  let F₀ : Matrix O N ℂ := (MvPolynomial.eval a₀ K.det)⁻¹ •
    Fnum.map (MvPolynomial.eval a₀)
  have hFnum : Fnum.map (MvPolynomial.eval a₀)=MvPolynomial.eval a₀ K.det • F₀ := by
    unfold F₀
    rw [smul_smul,mul_inv_cancel₀ hk₀,one_smul]
  have hfixed (o : O) (n : N) (h : (∀ l,o≠lowRow (B:=B) l) ∨
      (∀ b,n≠highNode b 4)) :
      F₀ o n=if rowIndex lengths 1 o=n then 1 else 0 := by
    have hz : (∀ l,J o l=0) ∨ (∀ b,H b n=0) := by
      rcases h with h|h
      · exact Or.inl (fun l => if_neg (h l))
      · exact Or.inr (fun b => if_neg (h b))
    have he := congrArg (MvPolynomial.eval a₀)
      (LeftRankOpen.repairNumerator_entry S J T H W Mp E.det o n hz)
    change MvPolynomial.eval a₀ (Fnum o n)=_ at he
    rw [map_mul] at he
    have hnum := congrArg (fun A : Matrix O N ℂ => A o n) hFnum
    change MvPolynomial.eval a₀ (Fnum o n)=
      MvPolynomial.eval a₀ K.det*F₀ o n at hnum
    rw [hnum] at he
    have h' := mul_left_cancel₀ hk₀ he
    by_cases hrow : rowIndex lengths 1 o=n <;> simpa [S,selectorPoly,hrow] using h'
  let color : B ⊕ L → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have htri (o : O) (n : N) (h : color o.1=false ∨ color n.1=true) :
      F₀ o n=if rowIndex lengths 1 o=n then 1 else 0 := by
    apply hfixed
    rcases h with h|h
    · left
      intro l he
      rw [he] at h
      exact Bool.noConfusion h
    · right
      intro b he
      rw [he] at h
      exact Bool.noConfusion h
  have hr := LeftStackedRank.free_left_stack_full_rank lengths x hn V₀ hV₀ color F₀ htri
  have hstack : ((LeftRankOpen.prescribedStackPoly E Fnum x).map
      (MvPolynomial.eval a₀))=
      (MvPolynomial.eval a₀ E.det*MvPolynomial.eval a₀ K.det) •
        FiniteDeformation.stack (F₀*V₀) (F₀*V₀*diagonal x) := by
    rw [LeftRankOpen.eval_prescribedStackPoly E Fnum x a₀ V₀ hE₀,
      hFnum]
    have hmul (A B : Matrix N N ℂ) :
        ((MvPolynomial.eval a₀ K.det • F₀)*A)*B =
          MvPolynomial.eval a₀ K.det • (F₀*A*B) := by
      rw [Matrix.smul_mul, Matrix.smul_mul]
    rw [hmul V₀ (diagonal x), Matrix.smul_mul]
    have hS : FiniteDeformation.stack
        (MvPolynomial.eval a₀ K.det • (F₀*V₀))
        (MvPolynomial.eval a₀ K.det • (F₀*V₀*diagonal x))=
        MvPolynomial.eval a₀ K.det •
          FiniteDeformation.stack (F₀*V₀) (F₀*V₀*diagonal x) := by
      ext i n
      cases i <;> rfl
    rw [hS,smul_smul]
  have hr₀ : ((LeftRankOpen.prescribedStackPoly E Fnum x).map
      (MvPolynomial.eval a₀)).rank=2*Fintype.card O := by
    rw [hstack,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hd₀ hk₀)),hr]
  obtain ⟨Q,hQ,hopen⟩ := LeftRankOpen.exists_prescribed_rank_open
    E S J T H W Mp hTJ x a₀ hd₀ hk₀ hr₀
  refine ⟨Q,hQ,?_⟩
  intro a ha
  obtain ⟨V,F,hV,hm,hfix,hrank⟩ := hopen a ha
  have hvactual : V*evaluation lengths 1 x (fun i g => a (i,g))=1 := by
    rw [← eval_evalPoly x a]
    exact hV
  refine ⟨V,F,hvactual,?_,hrank,?_⟩
  · intro o n h
    have hz : (∀ l,J o l=0) ∨ (∀ b,H b n=0) := by
      rcases h with h|h
      · exact Or.inl (fun l => if_neg (h l))
      · exact Or.inr (fun b => if_neg (h b))
    have h' := hfix o n hz
    by_cases hrow : rowIndex lengths 1 o=n <;> simpa [S,selectorPoly,hrow] using h'
  · have hd : MvPolynomial.eval a E.det≠0 := by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
      exact Matrix.det_ne_zero_of_left_inverse hV
    rw [hW a V hV,Matrix.mul_smul] at hm
    have hMp : Mp.map (MvPolynomial.eval a)=M := by
      ext l b
      simp [Mp,Matrix.map_apply]
    rw [hMp] at hm
    intro l b
    have he := congrArg (fun A : Matrix L B ℂ => A l b) hm
    simp only [Matrix.smul_apply,smul_eq_mul] at he
    have he' := mul_left_cancel₀ hd he
    rw [Matrix.mul_assoc,Matrix.mul_apply] at he'
    have hselect : (∑ o : O,MvPolynomial.eval a (T l o)*
        (F*(V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b : B => highNode b 1))) o b)=
        (F*(V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b : B => highNode b 1))) (lowRow (B:=B) l) b := by
      rw [Finset.sum_eq_single (lowRow (B:=B) l)]
      · simp [T,J,insertLow]
      · intro o _ hne
        simp [T,J,insertLow,hne]
      · simp
    change _=M l b at he'
    simp only [Matrix.map_apply] at he'
    rw [hselect] at he'
    simpa only [Matrix.mul_assoc] using he'

end FixedRepairOpen

#print axioms eval_evalPoly
#print axioms low_insert_inverse
#print axioms support_pole_block
#print axioms exists_fixed_single_pole_open
#print axioms high_action
#print axioms low_action
#print axioms chart_injective
#print axioms exists_inverse
#print axioms inverse_coordinates
#print axioms inverse_pole
#print axioms inverse_donor_all
#print axioms inverse_donor
#print axioms normalized_donor_data
#print axioms normalized_pole_data
#print axioms freeCoordinateRead_normalized
#print axioms exists_allocated_beta
#print axioms joint_normalized_read
#print axioms freeRow_reads
#print axioms projection_of_readers
#print axioms joint_prescribed_projection
#print axioms inverse_pole_high_final
#print axioms high_final_ne_col
#print axioms prescribe_single_pole
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
