import ResearchVerification.Friedland.RectH2.PoleInterpolation

/-! Original b2e8c89068627f75458d57a1ae0e8d33caf1e936,
partial-laurent-pole-repair-moving-ratios/PROOF.md §4; canonical
unbalanced-chain-complete-h2-paper/PROOF.md §5.
The monic quartics on the high right groups must take prescribed
nonzero values at two or three poles. Their roots must be simple,
nonzero and disjoint from the already selected nodes.
This proves the original finite-exception argument over ℂ.
It is not yet the actual right evaluation matrix prescription. -/
namespace ResearchVerification.Friedland.RectH2.PoleQuartic

open scoped BigOperators
open Polynomial

/-- The original one-parameter deformation. If the perturbation
polynomial and the base polynomial have no common root, and the
Wronskian is nonzero, there are only finitely many parameters
with a repeated root or a root in the finite forbidden set. -/
theorem avoid_bad_parameters (F N : Polynomial ℂ)
    (hcoprime : ∀ x : ℂ, N.eval x = 0 → F.eval x ≠ 0)
    (hW : F.derivative*N-F*N.derivative ≠ 0)
    (S : Set ℂ) (hS : S.Finite) :
    ∃ t : ℂ, (∀ x ∈ S, (F+Polynomial.C t*N).eval x ≠ 0) ∧
      (∀ x : ℂ, (F+Polynomial.C t*N).eval x = 0 →
        (F+Polynomial.C t*N).derivative.eval x ≠ 0) := by
  classical
  let W := F.derivative*N-F*N.derivative
  let bad (x : ℂ) := -F.eval x/N.eval x
  have hcrit : Set.Finite {x : ℂ | Polynomial.IsRoot W x} :=
    Polynomial.finite_setOfPred_isRoot hW
  have hfinite : (bad '' ({x : ℂ | Polynomial.IsRoot W x} ∪ S)).Finite :=
    (hcrit.union hS).image bad
  obtain ⟨t,ht⟩ := hfinite.exists_notMem
  have ht_eq (x : ℂ) (hx : (F+Polynomial.C t*N).eval x = 0) :
      N.eval x ≠ 0 ∧ t = bad x := by
    have he : F.eval x+t*N.eval x=0 := by
      simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hx
    have hn : N.eval x ≠ 0 := by
      intro hz
      have H := hcoprime x hz
      rw [hz,mul_zero,add_zero] at he
      exact H he
    refine ⟨hn,?_⟩
    change t = -F.eval x/N.eval x
    apply (eq_div_iff hn).mpr
    linear_combination he
  refine ⟨t,?_,?_⟩
  · intro x hx hzero
    obtain ⟨_,he⟩ := ht_eq x hzero
    exact ht ⟨x,Or.inr hx,he.symm⟩
  · intro x hzero hder
    obtain ⟨_,he⟩ := ht_eq x hzero
    have h0 : F.eval x+t*N.eval x=0 := by
      simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hzero
    have h1 : F.derivative.eval x+t*N.derivative.eval x=0 := by
      simpa only [Polynomial.derivative_add,Polynomial.derivative_C_mul,
        Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hder
    have hroot : Polynomial.IsRoot W x := by
      change W.eval x=0
      simp only [W,Polynomial.eval_sub,Polynomial.eval_mul]
      linear_combination N.eval x*h1-N.derivative.eval x*h0
    exact ht ⟨x,Or.inl hroot,he.symm⟩

/-- Monic quartic interpolation with no repeated or forbidden root.
The two- and three-pole constructions of the original proof are
the cases n=2 and n=3. The polynomial X^4 plus the degree<n
interpolant matches the required values; adding t times the nodal
polynomial leaves all pole values and the leading coefficient
unchanged. Nonzero values force the Wronskian to be nonzero at
a pole, so no appeal to a generic independent-root assumption. -/
theorem prescribed_quartic (n : ℕ) (hn : 0 < n) (hn3 : n ≤ 3)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (v : Fin n → ℂ) (hv : ∀ i, v i ≠ 0)
    (S : Set ℂ) (hS : S.Finite) :
    ∃ f : Polynomial ℂ, f.Monic ∧ f.natDegree=4 ∧
      (∀ i, f.eval (lam i)=v i) ∧
      (∀ x ∈ S, f.eval x ≠ 0) ∧
      (∀ x : ℂ, f.eval x=0 → f.derivative.eval x ≠ 0) := by
  classical
  let H := Lagrange.interpolate Finset.univ lam (fun i => v i-(lam i)^4)
  let F := (Polynomial.X : Polynomial ℂ)^4+H
  let N := Lagrange.nodal Finset.univ lam
  have hH : H.natDegree ≤ n-1 := by
    change (Lagrange.interpolate Finset.univ lam
      (fun i => v i-(lam i)^4)).natDegree ≤ n-1
    rw [Lagrange.interpolate_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,zero_add,Lagrange.natDegree_basis hlam.injOn hi]
    simp
  have hX : ((Polynomial.X : Polynomial ℂ)^4).natDegree=4 := by simp
  have hLt : H.natDegree < ((Polynomial.X : Polynomial ℂ)^4).natDegree := by
    rw [hX]
    omega
  have hFmonic : F.Monic :=
    (Polynomial.monic_X_pow 4).add_of_left (Polynomial.degree_lt_degree hLt)
  have hFd : F.natDegree=4 := by
    change ((Polynomial.X : Polynomial ℂ)^4+H).natDegree=4
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hLt,hX]
  have hNd : N.natDegree=n := by simp [N]
  have hFeval (i : Fin n) : F.eval (lam i)=v i := by
    have h := Lagrange.eval_interpolate_at_node
      (r:=fun j => v j-(lam j)^4) hlam.injOn (Finset.mem_univ i)
    simp only [F,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X]
    change (lam i)^4+H.eval (lam i)=v i
    change H.eval (lam i)=v i-(lam i)^4 at h
    rw [h]
    ring
  have hNeval (i : Fin n) : N.eval (lam i)=0 :=
    Lagrange.eval_nodal_at_node (v:=lam) (Finset.mem_univ i)
  have hNder (i : Fin n) : N.derivative.eval (lam i) ≠ 0 := by
    change (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) ≠ 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)]
    apply Lagrange.eval_nodal_not_at_node
    intro j hj he
    exact (Finset.mem_erase.mp hj).1 (hlam he).symm
  have hcoprime (x : ℂ) (hx : N.eval x=0) : F.eval x ≠ 0 := by
    have hex : ∃ i : Fin n, x=lam i := by
      by_contra! h
      have H' : N.eval x ≠ 0 := by
        apply Lagrange.eval_nodal_not_at_node
        intro i _
        exact h i
      exact H' hx
    obtain ⟨i,rfl⟩ := hex
    rw [hFeval]
    exact hv i
  have hW : F.derivative*N-F*N.derivative ≠ 0 := by
    intro he
    let i : Fin n := ⟨0,hn⟩
    have hh := congrArg (Polynomial.eval (lam i)) he
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_zero,
      hNeval,mul_zero,hFeval,zero_sub] at hh
    exact (mul_ne_zero (hv i) (hNder i)) (neg_eq_zero.mp hh)
  obtain ⟨t,havoid,hsimple⟩ := avoid_bad_parameters F N hcoprime hW S hS
  have hsmall : (Polynomial.C t*N).natDegree < F.natDegree := by
    have H' : (Polynomial.C t*N).natDegree ≤ n :=
      Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C,hNd,zero_add])
    omega
  refine ⟨F+Polynomial.C t*N,
    hFmonic.add_of_left (Polynomial.degree_lt_degree hsmall),?_,?_,havoid,hsimple⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hsmall,hFd]
  · intro i
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      hFeval,hNeval,mul_zero,add_zero]

/-- The same regularity conditions for one high group in the
original right evaluation chart. -/
def QuarticSpec {n : ℕ} (lam : Fin n → ℂ) (v : Fin n → ℂ)
    (S : Set ℂ) (f : Polynomial ℂ) : Prop :=
  f.Monic ∧ f.natDegree=4 ∧
    (∀ i, f.eval (lam i)=v i) ∧
    (∀ x ∈ S, f.eval x ≠ 0) ∧
    (∀ x : ℂ, f.eval x=0 → f.derivative.eval x ≠ 0)

/-- Choose all high-group quartics in succession, adjoining the
roots of previously chosen polynomials to the finite forbidden
set. This is the disjoint-root choice in the original paper. -/
theorem disjoint_quartics {B : Type} [Fintype B]
    (n : ℕ) (hn : 0 < n) (hn3 : n ≤ 3)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (v : B → Fin n → ℂ) (hv : ∀ b i, v b i ≠ 0)
    (S : Set ℂ) (hS : S.Finite) :
    ∃ f : B → Polynomial ℂ,
      (∀ b, QuarticSpec lam (v b) S (f b)) ∧
      (∀ b c, b ≠ c → ∀ x : ℂ, (f b).eval x=0 → (f c).eval x ≠ 0) := by
  classical
  have hfamily (s : Finset B) : ∃ f : B → Polynomial ℂ,
      (∀ b ∈ s, QuarticSpec lam (v b) S (f b)) ∧
      (∀ b ∈ s, ∀ c ∈ s, b ≠ c → ∀ x : ℂ,
        (f b).eval x=0 → (f c).eval x ≠ 0) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0,by simp,by simp⟩
    | @insert b s hb ih =>
      obtain ⟨f,hf,hdisj⟩ := ih
      let oldRoots : Finset ℂ := s.biUnion (fun j => (f j).roots.toFinset)
      let S' : Set ℂ := S ∪ (↑oldRoots : Set ℂ)
      have hS' : S'.Finite := hS.union oldRoots.finite_toSet
      obtain ⟨F,hmon,hdeg,hval,havoid,hsimple⟩ :=
        prescribed_quartic n hn hn3 lam hlam (v b) (hv b) S' hS'
      have hF : QuarticSpec lam (v b) S F :=
        ⟨hmon,hdeg,hval,fun x hx => havoid x (Or.inl hx),hsimple⟩
      have hold (j : B) (hj : j ∈ s) (x : ℂ) (hx : (f j).eval x=0) :
          F.eval x ≠ 0 := by
        apply havoid x
        right
        change x ∈ oldRoots
        exact Finset.mem_biUnion.mpr ⟨j,hj,Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (hf j hj).1.ne_zero).mpr hx)⟩
      let g (j : B) := if j=b then F else f j
      refine ⟨g,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with he|hj
        · subst j
          simpa only [g,if_pos rfl] using hF
        · have hne : j ≠ b := fun he => hb (he ▸ hj)
          simpa only [g,if_neg hne] using hf j hj
      · intro i hi j hj hij x hx
        rcases Finset.mem_insert.mp hi with he|hi
        · subst i
          have hj' : j ∈ s := by
            rcases Finset.mem_insert.mp hj with he|h
            · exact (hij he.symm).elim
            · exact h
          have hjb : j ≠ b := Ne.symm hij
          have hx' : F.eval x=0 := by simpa only [g,if_pos rfl] using hx
          intro hz
          have hz' : (f j).eval x=0 := by simpa only [g,if_neg hjb] using hz
          exact hold j hj' x hz' hx'
        · have hib : i ≠ b := fun he => hb (he ▸ hi)
          have hx' : (f i).eval x=0 := by simpa only [g,if_neg hib] using hx
          rcases Finset.mem_insert.mp hj with he|hj
          · subst j
            simpa only [g,if_pos rfl] using hold i hi x hx'
          · have hjb : j ≠ b := fun he => hb (he ▸ hj)
            simpa only [g,if_neg hjb] using hdisj i hi j hj hij x hx'
  obtain ⟨f,hf,hd⟩ := hfamily Finset.univ
  exact ⟨f,fun b => hf b (Finset.mem_univ b),
    fun b c hne => hd b (Finset.mem_univ b) c (Finset.mem_univ c) hne⟩

/-- Canonical paper §5, at the coalesced low node z0. The actual
right moment formula is beta * lambda * f(z0) /
((z0-lambda)*f(lambda)). Its row multipliers are freely prescribed
at two or three poles by the regular disjoint quartics above.
This is a limiting formula only: the subsequent passage to a
finite distinct-node evaluation chart and the rank-open argument
remain separate obligations. -/
theorem coalesced_right_prescription {B L : Type} [Fintype B]
    (n : ℕ) (hn : 0 < n) (hn3 : n ≤ 3)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hlam0 : ∀ i, lam i ≠ 0)
    (z0 : ℂ) (hz : ∀ i, z0 ≠ lam i)
    (a : B → Fin n → ℂ) (ha : ∀ b i, a b i ≠ 0)
    (M : B → L → ℂ) (S : Set ℂ) (hS : S.Finite) :
    ∃ f : B → Polynomial ℂ, ∃ beta : B → L → ℂ,
      (∀ b, QuarticSpec lam
        (fun i => lam i/((z0-lam i)*a b i)) (insert z0 (insert 0 S)) (f b)) ∧
      (∀ b c, b ≠ c → ∀ x : ℂ, (f b).eval x=0 → (f c).eval x ≠ 0) ∧
      (∀ b l i,
        beta b l*lam i*(f b).eval z0/
          ((z0-lam i)*(f b).eval (lam i))=a b i*M b l) := by
  let v (b : B) (i : Fin n) := lam i/((z0-lam i)*a b i)
  have hv (b : B) (i : Fin n) : v b i ≠ 0 :=
    div_ne_zero (hlam0 i) (mul_ne_zero (sub_ne_zero.mpr (hz i)) (ha b i))
  obtain ⟨f,hf,hdisj⟩ := disjoint_quartics n hn hn3 lam hlam v hv
    (insert z0 (insert 0 S)) ((hS.insert 0).insert z0)
  have hnode (b : B) : (f b).eval z0 ≠ 0 :=
    (hf b).2.2.2.1 z0 (Set.mem_insert z0 _)
  let beta (b : B) (l : L) := M b l/(f b).eval z0
  refine ⟨f,beta,hf,hdisj,?_⟩
  intro b l i
  have he := (hf b).2.2.1 i
  change (f b).eval (lam i)=lam i/((z0-lam i)*a b i) at he
  change M b l/(f b).eval z0*lam i*(f b).eval z0/
    ((z0-lam i)*(f b).eval (lam i))=a b i*M b l
  rw [he]
  field_simp [hnode b,hlam0 i,sub_ne_zero.mpr (hz i),ha b i]

/-- The prescribed simple monic quartic really is the nodal
polynomial of four distinct complex evaluation nodes. This is
the fundamental-theorem-of-algebra step in the original §5. -/
theorem quartic_as_nodal (f : Polynomial ℂ)
    (hm : f.Monic) (hd : f.natDegree=4)
    (hs : ∀ x : ℂ,f.eval x=0 → f.derivative.eval x≠0) :
    ∃ x : Fin 4 → ℂ, Function.Injective x ∧
      (∀ i,f.eval (x i)=0) ∧ Lagrange.nodal Finset.univ x=f := by
  classical
  have hnodup : f.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    rw [Polynomial.count_roots]
    by_contra! h
    have hr : f.IsRoot a := by
      apply (Polynomial.mem_roots hm.ne_zero).mp
      rw [← Polynomial.count_roots] at h
      exact Multiset.count_pos.mp (show 0<f.roots.count a by omega)
    have hder := Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p:=f) (t:=a) (n:=1) h
    have hz : f.derivative.eval a=0 := by
      simpa only [Function.iterate_one,Polynomial.IsRoot.def] using hder
    exact hs a hr hz
  have hc : Fintype.card ↥(f.roots.toFinset)=4 := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup hnodup,
      IsAlgClosed.card_roots_eq_natDegree,hd]
  let e : Fin 4 ≃ ↥(f.roots.toFinset) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
  let x : Fin 4 → ℂ := fun i => (e i).val
  have hi : Function.Injective x := Subtype.val_injective.comp e.injective
  have hr (i : Fin 4) : f.eval (x i)=0 :=
    (Polynomial.mem_roots hm.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property)
  refine ⟨x,hi,hr,?_⟩
  have he : f.degree=(4:WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
    rfl
  apply Polynomial.eq_of_degree_le_of_eval_index_eq
    (s:=Finset.univ) (v:=x) hi.injOn
  · simp [Lagrange.degree_nodal]
  · rw [Lagrange.degree_nodal,he]
    simp
  · rw [(Lagrange.nodal_monic (s:=Finset.univ) (v:=x)).leadingCoeff,
      hm.leadingCoeff]
  · intro i _
    rw [Lagrange.eval_nodal_at_node (Finset.mem_univ i),hr i]

#print axioms quartic_as_nodal
#print axioms avoid_bad_parameters
#print axioms prescribed_quartic
#print axioms disjoint_quartics
#print axioms coalesced_right_prescription
end ResearchVerification.Friedland.RectH2.PoleQuartic
