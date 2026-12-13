import ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation

/-! Original b2e8c890 §4 and b96e7b6, canonical paper §5.
The right chart has high length-one groups and low singleton
groups. Extra high weights occur only in the low rows. The
actual weighted evaluation matrix is used throughout, with the
original exponents -1 through 3t-1. The low/high pole moment
is derived from its inverse, not prescribed as a free entry. -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart

open Matrix WeightedMoments TriangularPoleInterpolation
open scoped BigOperators

variable {B L : Type}

abbrev lengths : B ⊕ L → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

abbrev Nodes (B L : Type) := Index (lengths (B:=B) (L:=L)) 0

def highNode (b : B) (i : Fin 4) : Nodes B L := ⟨.inl b,i⟩
def lowNode (l : L) : Nodes B L := ⟨.inr l,0⟩

def nodes (x : B → Fin 4 → ℂ) (z : L → ℂ) : Nodes B L → ℂ
  | ⟨.inl b,i⟩ => x b i
  | ⟨.inr l,_⟩ => z l

def weights [DecidableEq B] [DecidableEq L] (beta : B → L → ℂ) :
    Nodes B L → B ⊕ L → ℂ
  | ⟨.inl b,_⟩,.inl c => if c=b then 1 else 0
  | ⟨.inl _,_⟩,.inr _ => 0
  | ⟨.inr l,_⟩,.inl b => beta b l
  | ⟨.inr l,_⟩,.inr k => if k=l then 1 else 0

noncomputable def chart [DecidableEq B] [DecidableEq L]
    (x : B → Fin 4 → ℂ) (z : L → ℂ) (beta : B → L → ℂ) :
    Matrix (Nodes B L) (Nodes B L) ℂ :=
  evaluation lengths 0 (nodes x z) (weights beta)

section Actions
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

/-- High rows only read their own four polynomial coefficients. -/
theorem high_action (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (beta : B → L → ℂ) (v : Nodes B L → ℂ) (b : B) (i : Fin 4) :
    (chart x z beta).mulVec v (highNode b i) =
      (x b i)⁻¹*(∑ j : Fin 4,(x b i)^j.val*v (highNode b j)) := by
  classical
  change (∑ n : Nodes B L, chart x z beta (highNode b i) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ c : B,∑ j : Fin 4,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))+
    (∑ k : L,∑ j : Fin 1,0*(x b i)⁻¹*(x b i)^j.val*v ⟨.inr k,j⟩)=_
  have h : (∑ c : B,∑ j : Fin 4,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))=
    ∑ j : Fin 4,(x b i)⁻¹*(x b i)^j.val*v (highNode b j) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne
      simp [hne]
    · simp
  rw [h]
  simp only [zero_mul,Finset.sum_const_zero,add_zero,mul_assoc,Finset.mul_sum]

/-- The singleton low row reads its own scalar and the high
polynomial evaluations multiplied by its actual extra weights. -/
theorem low_action (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (beta : B → L → ℂ) (v : Nodes B L → ℂ) (l : L) :
    (chart x z beta).mulVec v (lowNode l) =
      (z l)⁻¹*((∑ b : B,beta b l*
        (∑ j : Fin 4,(z l)^j.val*v (highNode b j)))+v (lowNode l)) := by
  classical
  change (∑ n : Nodes B L, chart x z beta (lowNode l) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ b : B,∑ j : Fin 4,beta b l*(z l)⁻¹*(z l)^j.val*v (highNode b j))+
    (∑ k : L,∑ j : Fin 1,(if k=l then (1:ℂ) else 0)*(z l)⁻¹*
      (z l)^j.val*v ⟨.inr k,j⟩)=_
  have h : (∑ k : L,∑ j : Fin 1,(if k=l then (1:ℂ) else 0)*(z l)⁻¹*
      (z l)^j.val*v ⟨.inr k,j⟩)=(z l)⁻¹*v (lowNode l) := by
    rw [Finset.sum_eq_single l]
    · simp [lowNode]
      exact Or.inl rfl
    · intro k _ hne
      simp [hne]
    · simp
  rw [h,mul_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Invertibility of the original triangular weighted chart for
all such weights, by the four-node Vandermonde blocks and the
singleton pivots. -/
theorem chart_injective (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (beta : B → L → ℂ) (hx : ∀ b,Function.Injective (x b))
    (hx0 : ∀ b i,x b i ≠ 0) (hz0 : ∀ l,z l ≠ 0) :
    Function.Injective (chart x z beta).mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  have hh (b : B) : (fun j : Fin 4 => v (highNode b j))=0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hx b)
    intro i
    have H := congrFun hv (highNode b i)
    rw [high_action] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hx0 b i))
  have hhigh (b : B) (j : Fin 4) : v (highNode b j)=0 := congrFun (hh b) j
  have hlow (l : L) : v (lowNode l)=0 := by
    have H := congrFun hv (lowNode l)
    rw [low_action] at H
    simp only [hhigh,mul_zero,Finset.sum_const_zero,zero_add] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hz0 l))
  funext n
  rcases n with ⟨b,i⟩
  rcases b with b|l
  · exact hhigh b i
  · have he : i=0 := Subsingleton.elim (α := Fin 1) _ _
    subst i
    exact hlow l

theorem exists_inverse (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (beta : B → L → ℂ) (hx : ∀ b,Function.Injective (x b))
    (hx0 : ∀ b i,x b i ≠ 0) (hz0 : ∀ l,z l ≠ 0) :
    ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,V*chart x z beta=1 := by
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (FiniteDeformation.transpose_surjective _ (chart_injective x z beta hx hx0 hz0))
  refine ⟨C.transpose,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
    using congrArg (fun M : Matrix (Nodes B L) (Nodes B L) ℂ => M.transpose) hC

end Actions

section Pole
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

/-- Exact low singleton coefficient of the actual weighted inverse
applied to the pole-weighted high exponent-zero column. -/
theorem inverse_pole_entry (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (beta : B → L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l,z l ≠ 0) (lam : ℂ)
    (hxl : ∀ b i,x b i ≠ lam) (hzl : ∀ l,z l ≠ lam)
    (b : B) (l : L) :
    let f := Lagrange.nodal Finset.univ (x b)
    (V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))) (lowNode l) =
      beta b l*lam*f.eval (z l)/((z l-lam)*f.eval lam) := by
  classical
  dsimp only
  let P := highInterpolant (x b) lam
  let v : Nodes B L → ℂ := fun n =>
    match n with
    | ⟨.inl c,i⟩ => if c=b then P.coeff i.val else 0
    | ⟨.inr k,_⟩ => beta b k*(z k/(z k-lam)-P.eval (z k))
  let rhs : Nodes B L → ℂ := fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1)
  have hpoly (w : ℂ) :
      (∑ j : Fin 4,w^j.val*P.coeff j.val)=P.eval w := by
    simpa only [mul_comm] using eval_fin_le 4 P
      (by have H := high_degree (x b) (hx b) lam; change P.natDegree ≤ 3 at H; omega) w
  have hrow (c : B) (w : ℂ) :
      (∑ j : Fin 4,w^j.val*v (highNode c j))=
        if c=b then P.eval w else 0 := by
    by_cases he : c=b
    · subst c
      simp only [v,highNode,if_pos rfl]
      exact hpoly w
    · simp [v,highNode,he]
  have hsol : (chart x z beta).mulVec v=rhs := by
    funext n
    rcases n with ⟨c,i⟩
    rcases c with c|k
    · change (chart x z beta).mulVec v (highNode c i)=rhs (highNode c i)
      rw [high_action x z beta v c i,hrow]
      by_cases he : c=b
      · subst c
        rw [if_pos rfl]
        have H : P.eval (x b i)=x b i/(x b i-lam) :=
          high_at_node (x b) (hx b) lam i
        rw [H]
        change (x b i)⁻¹*(x b i/(x b i-lam))=
          (x b i-lam)⁻¹*((if b=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^1)
        rw [if_pos rfl]
        field_simp [hx0 b i,sub_ne_zero.mpr (hxl b i)]
      · rw [if_neg he,mul_zero]
        change 0=(x c i-lam)⁻¹*
          ((if b=c then (1:ℂ) else 0)*(x c i)⁻¹*(x c i)^1)
        simp [Ne.symm he]
    · have hi : i=0 := Subsingleton.elim (α := Fin 1) _ _
      subst i
      change (chart x z beta).mulVec v (lowNode k)=rhs (lowNode k)
      rw [low_action]
      simp_rw [hrow]
      have H : (∑ c : B,beta c k*(if c=b then P.eval (z k) else 0))=
          beta b k*P.eval (z k) := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hne
          simp [hne]
        · simp
      rw [H]
      change (z k)⁻¹*(beta b k*P.eval (z k)+
        beta b k*(z k/(z k-lam)-P.eval (z k)))=
          (z k-lam)⁻¹*(beta b k*(z k)⁻¹*(z k)^1)
      field_simp [hz0 k,sub_ne_zero.mpr (hzl k)]
      all_goals ring
  have H := congrArg (fun w => V.mulVec w) hsol
  rw [Matrix.mulVec_mulVec,hV,Matrix.one_mulVec] at H
  have He := congrFun H (lowNode l)
  change beta b l*(z l/(z l-lam)-P.eval (z l))=
    V.mulVec rhs (lowNode l) at He
  change V.mulVec rhs (lowNode l)=_
  rw [← He]
  have hh := high_residual (x b) (hx b) lam (z l) (hxl b) (hzl l)
  change z l/(z l-lam)-P.eval (z l)=_ at hh
  rw [hh]
  ring

/-- The same coefficient is precisely the low-output/high-input
entry of the original selected moment. Transposing it gives the
right matrix of the floor-zero repair. -/
theorem selected_pole_entry (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (beta : B → L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l,z l ≠ 0) (lam : ℂ)
    (hxl : ∀ b i,x b i ≠ lam) (hzl : ∀ l,z l ≠ lam)
    (b : B) (l : L) :
    let f := Lagrange.nodal Finset.univ (x b)
    (projection lengths 0 V * diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹) *
      columns lengths 0 (nodes x z) (weights beta)) ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩ =
      beta b l*lam*f.eval (z l)/((z l-lam)*f.eval lam) := by
  dsimp only
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,columns,Matrix.submatrix_apply,id_eq]
  change (∑ n : Nodes B L,V (lowNode l) n*(nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))=_
  simp_rw [show ∀ n, V (lowNode l) n*(nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1) = V (lowNode l) n*((nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1)) from fun n => mul_assoc _ _ _]
  exact inverse_pole_entry x z beta V hV hx hx0 hz0 lam hxl hzl b l

/-- Original f1228468 §3, floor zero and one pole: the actual extra
high weights in the low singleton rows prescribe every right repair
coefficient independently. All high and low nodes can stay fixed.
No coalescence or free normal-matrix assumption is used in this case. -/
theorem prescribe_single_pole
    (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (hx : ∀ b,Function.Injective (x b))
    (hx0 : ∀ b i,x b i ≠ 0) (hz0 : ∀ l,z l ≠ 0)
    (lam : ℂ) (hlam : lam ≠ 0)
    (hxl : ∀ b i,x b i ≠ lam) (hzl : ∀ l,z l ≠ lam)
    (hxz : ∀ b i l,x b i ≠ z l)
    (M : Matrix B L ℂ) :
    ∃ beta : B → L → ℂ,
      ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,
        V*chart x z beta=1 ∧
        ∀ b l,
          (projection lengths 0 V *
            diagonal (fun n : Nodes B L => (nodes x z n-lam)⁻¹) *
            columns lengths 0 (nodes x z) (weights beta))
              ⟨.inr l,0⟩ ⟨.inl b,(0 : Fin 1)⟩=M b l := by
  classical
  let f (b : B) := Lagrange.nodal Finset.univ (x b)
  have hf (b : B) : (f b).eval lam ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hxl b i)
  have hfz (b : B) (l : L) : (f b).eval (z l) ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hxz b i l)
  let a (b : B) (l : L) :=
    lam*(f b).eval (z l)/((z l-lam)*(f b).eval lam)
  have ha (b : B) (l : L) : a b l ≠ 0 :=
    div_ne_zero (mul_ne_zero hlam (hfz b l))
      (mul_ne_zero (sub_ne_zero.mpr (hzl l)) (hf b))
  let beta (b : B) (l : L) := M b l/a b l
  obtain ⟨V,hV⟩ := exists_inverse x z beta hx hx0 hz0
  refine ⟨beta,V,hV,?_⟩
  intro b l
  rw [selected_pole_entry x z beta V hV hx hx0 hz0 lam hxl hzl b l]
  change beta b l*lam*(f b).eval (z l)/
    ((z l-lam)*(f b).eval lam)=M b l
  calc
    _ = beta b l*a b l := by
      simp only [a,div_eq_mul_inv]
      ring
    _ = M b l := div_mul_cancel₀ _ (ha b l)

end Pole

section ActualMultiPole
variable {A G P : Type} [Fintype B] [Fintype L] [Fintype A]
  [Fintype G] [Fintype P] [DecidableEq B] [DecidableEq L]

/-- Use a single actual right chart to realize the sum of all
prescribed pole products. The rank of the coalesced repair is
preserved at finite distinct low nodes, with the same high
polynomials, pole values and weights. -/
theorem actual_rank_of_coalesced (M : P → G → A → ℂ)
    (f : B → Polynomial ℂ) (lam : P → ℂ) (beta : B → L → ℂ)
    (z0 : ℂ) (hz0 : z0≠0) (hzlam : ∀ i,z0≠lam i)
    (hm : ∀ b,(f b).Monic) (hd : ∀ b,(f b).natDegree=4)
    (hs : ∀ b x,(f b).eval x=0 → (f b).derivative.eval x≠0)
    (hfzero : ∀ b,(f b).eval 0≠0)
    (hflam : ∀ b i,(f b).eval (lam i)≠0)
    (hf0 : ∀ b,(f b).eval z0≠0)
    (hdisj : ∀ b c,b≠c → ∀ x : ℂ,(f b).eval x=0 → (f c).eval x≠0) :
    ∃ x : B → Fin 4 → ℂ, ∃ z : L → ℂ,
      ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,
        Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧
        (∀ n i,nodes x z n≠lam i) ∧ V*chart x z beta=1 ∧
        (PoleFinitePerturbation.repairMatrix M f lam beta (fun _ => z0)).rank≤
          (Matrix.of (fun (q : G × B) (p : A × L) =>
            ∑ i : P,M i q.1 p.1*
              (projection lengths 0 V*
                diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
                columns lengths 0 (nodes x z) (weights beta))
                ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩) :
            Matrix (G × B) (A × L) ℂ).rank := by
  classical
  choose x hx hroot hf using fun b => PoleQuartic.quartic_as_nodal
    (f b) (hm b) (hd b) (hs b)
  have hx0 (b : B) (i : Fin 4) : x b i≠0 := by
    intro he
    have h := hroot b i
    rw [he] at h
    exact hfzero b h
  have hxl (b : B) (i : Fin 4) (p : P) : x b i≠lam p := by
    intro he
    have h := hroot b i
    rw [he] at h
    exact hflam b p h
  let slope : L → ℂ := fun l => ((Fintype.equivFin L l).val:ℂ)
  have hsl : Function.Injective slope := by
    intro a b he
    apply (Fintype.equivFin L).injective
    apply Fin.ext
    dsimp [slope] at he
    exact_mod_cast he
  obtain ⟨z,hz,hznon,hzl,hfz,hr⟩ :=
    PoleFinitePerturbation.separated_right_rank M f lam beta z0 hz0 hzlam
      hflam hf0 slope hsl
  obtain ⟨V,hV⟩ := exists_inverse x z beta hx hx0 hznon
  have hxz (b : B) (i : Fin 4) (l : L) : x b i≠z l := by
    intro he
    have h := hroot b i
    rw [he] at h
    exact hfz b l h
  have hnodes : Function.Injective (nodes x z) := by
    rintro ⟨g,i⟩ ⟨h,j⟩ he
    rcases g with g|g <;> rcases h with h|h
    · change x g i=x h j at he
      have hgh : g=h := by
        by_contra hne
        have hz' : (f h).eval (x g i)=0 := by rw [he]; exact hroot h j
        exact hdisj g h hne (x g i) (hroot g i) hz'
      subst h
      have hij : i=j := hx g he
      subst j
      rfl
    · exact (hxz g i h he).elim
    · exact (hxz h j g he.symm).elim
    · have hgh : g=h := hz he
      subst h
      have hij : i=j := Subsingleton.elim (α := Fin 1) _ _
      subst j
      rfl
  refine ⟨x,z,V,hnodes,?_,?_,hV,?_⟩
  · rintro ⟨g,i⟩
    rcases g with g|g
    · exact hx0 g i
    · exact hznon g
  · rintro ⟨g,i⟩ p
    rcases g with g|g
    · exact hxl g i p
    · exact hzl g p
  have heq : (Matrix.of (fun (q : G × B) (p : A × L) =>
          ∑ i : P,M i q.1 p.1*
            (projection lengths 0 V*
              diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
              columns lengths 0 (nodes x z) (weights beta))
              ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩) :
          Matrix (G × B) (A × L) ℂ)=
        PoleFinitePerturbation.repairMatrix M f lam beta z := by
    ext q p
    change (∑ i : P,M i q.1 p.1*
      (projection lengths 0 V*
        diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
        columns lengths 0 (nodes x z) (weights beta))
        ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩)=_
    unfold PoleFinitePerturbation.repairMatrix
    apply Finset.sum_congr rfl
    intro i _
    rw [selected_pole_entry x z beta V hV hx hx0 hznon (lam i)
      (fun b j => hxl b j i) (fun l => hzl l i),hf q.2]
    rfl
  rw [heq]
  exact hr

end ActualMultiPole

#print axioms actual_rank_of_coalesced
#print axioms high_action
#print axioms low_action
#print axioms chart_injective
#print axioms exists_inverse
#print axioms inverse_pole_entry
#print axioms selected_pole_entry
#print axioms prescribe_single_pole
end ResearchVerification.Friedland.RectH2.TriangularRightChart
