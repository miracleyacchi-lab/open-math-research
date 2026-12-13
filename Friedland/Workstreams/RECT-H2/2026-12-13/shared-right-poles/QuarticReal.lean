import Compression

section
set_option maxHeartbeats 1400000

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

end ResearchVerification.Friedland.RectH2.PoleQuartic

/-! Canonical unbalanced-chain-complete-h2-paper/PROOF.md §5:
a nonzero rank minor persists as the coalesced low nodes separate
to finite distinct nodes. Here the floor-zero right coefficient
formula is literal. The selected unowned-node perturbation and
identification of this formula with the original evaluation inverse
are separate obligations; this is not the complete unbalanced gate. -/
namespace ResearchVerification.Friedland.RectH2.PoleFinitePerturbation

open Matrix Module Filter
open scoped BigOperators Topology

section Rank
variable {I J : Type} [Fintype I] [Fintype J]

/-- Fix the compression and right inverse at the original witness.
Their determinant is nonzero at zero and remains nonzero nearby.
No choice of a new compression at every parameter is used. -/
theorem rank_persists (A : ℂ → Matrix I J ℂ)
    (hc : ContinuousAt A 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), (A 0).rank ≤ (A t).rank := by
  classical
  obtain ⟨B,hB⟩ := GenericRankOpen.rank_compression (A 0)
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hB
  have hd : ContinuousAt (fun t : ℂ => (B*A t*C).det) 0 := by
    have h : Continuous (fun M : Matrix I J ℂ => (B * M * C).det) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_det
    exact h.continuousAt.comp hc
  have hd0 : (B*A 0*C).det ≠ 0 := by
    rw [hC,Matrix.det_one]
    exact one_ne_zero
  filter_upwards [hd.eventually_ne hd0] with t ht
  have hs : Function.Surjective (B*A t*C).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
  have hsur : Function.Surjective (B*A t).mulVec := by
    intro y
    obtain ⟨v,hv⟩ := hs y
    exact ⟨C.mulVec v,(Matrix.mulVec_mulVec _ _ _).trans hv⟩
  have hr : (B*A t).rank=(A 0).rank := by
    change finrank ℂ (LinearMap.range (B*A t).mulVecLin)=_
    rw [LinearMap.range_eq_top.mpr hsur,finrank_top]
    simp
  rw [← hr]
  exact Matrix.rank_mul_le_right B (A t)

/-- All finite regularity conditions hold together with the original
rank lower bound at a genuinely nonzero finite parameter. -/
theorem exists_nonzero_rank (A : ℂ → Matrix I J ℂ)
    (hc : ContinuousAt A 0) {P : ℂ → Prop}
    (hP : ∀ᶠ t in 𝓝 (0 : ℂ), P t) :
    ∃ t : ℂ, t ≠ 0 ∧ P t ∧ (A 0).rank ≤ (A t).rank := by
  have hgood : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      P t ∧ (A 0).rank ≤ (A t).rank :=
    (hP.and (rank_persists A hc)).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 :=
    self_mem_nhdsWithin
  obtain ⟨t,ht,hr⟩ := (hne.and hgood).exists
  exact ⟨t,ht,hr⟩

end Rank

section Pole
variable {B L A G P : Type} [Fintype B] [Fintype L] [Fintype A]
  [Fintype G] [Fintype P]

/-- The actual floor-zero right moment coefficient, before any
normalization or substitution of abstract independent entries. -/
noncomputable def rightValue (f : B → Polynomial ℂ) (lam : P → ℂ)
    (beta : B → L → ℂ) (z : L → ℂ) (i : P) (b : B) (l : L) : ℂ :=
  beta b l*lam i*(f b).eval (z l)/((z l-lam i)*(f b).eval (lam i))

/-- Literal matrix of the projected Kronecker sum. The left matrices
are fixed here at the prescribed abstract witness, exactly as in the
right rank-open argument of the original proof. -/
noncomputable def repairMatrix (M : P → G → A → ℂ)
    (f : B → Polynomial ℂ) (lam : P → ℂ) (beta : B → L → ℂ)
    (z : L → ℂ) : Matrix (G × B) (A × L) ℂ :=
  fun q p => ∑ i : P,M i q.1 p.1*rightValue f lam beta z i q.2 p.2

/-- Straight-line separation of the low nodes. The rank-open
argument uses the same high polynomials and fixed beta coefficients
throughout the perturbation. -/
theorem separated_right_rank (M : P → G → A → ℂ)
    (f : B → Polynomial ℂ) (lam : P → ℂ) (beta : B → L → ℂ)
    (z0 : ℂ) (hz0 : z0 ≠ 0)
    (hzlam : ∀ i,z0 ≠ lam i)
    (hflam : ∀ b i,(f b).eval (lam i) ≠ 0)
    (hf0 : ∀ b,(f b).eval z0 ≠ 0)
    (slope : L → ℂ) (hslope : Function.Injective slope) :
    ∃ z : L → ℂ, Function.Injective z ∧
      (∀ l,z l ≠ 0) ∧ (∀ l i,z l ≠ lam i) ∧
      (∀ b l,(f b).eval (z l) ≠ 0) ∧
      (repairMatrix M f lam beta (fun _ => z0)).rank ≤
        (repairMatrix M f lam beta z).rank := by
  classical
  let z (t : ℂ) (l : L) := z0+t*slope l
  have hz (l : L) : Continuous (fun t => z t l) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hzbase (l : L) : z 0 l=z0 := by simp [z]
  have hright (i : P) (b : B) (l : L) :
      ContinuousAt (fun t => rightValue f lam beta (z t) i b l) 0 := by
    unfold rightValue
    have hnum : Continuous (fun t : ℂ => beta b l*lam i*(f b).eval (z t l)) :=
      continuous_const.mul ((f b).continuous.comp (hz l))
    have hden : Continuous (fun t : ℂ => (z t l-lam i)*(f b).eval (lam i)) :=
      ((hz l).sub continuous_const).mul continuous_const
    exact hnum.continuousAt.div hden.continuousAt
      (by rw [hzbase]; exact mul_ne_zero (sub_ne_zero.mpr (hzlam i)) (hflam b i))
  let N (t : ℂ) := repairMatrix M f lam beta (z t)
  have hN : ContinuousAt N 0 := by
    apply continuousAt_pi.mpr
    intro q
    apply continuousAt_pi.mpr
    intro p
    change ContinuousAt (fun t : ℂ => ∑ i : P,
      M i q.1 p.1*rightValue f lam beta (z t) i q.2 p.2) 0
    apply tendsto_finsetSum
    intro i _
    exact continuousAt_const.mul (hright i q.2 p.2)
  have hreg1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ l,z t l ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro l
    exact (hz l).continuousAt.eventually_ne (by rw [hzbase]; exact hz0)
  have hreg2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ l i,z t l ≠ lam i := by
    apply Filter.eventually_all.mpr
    intro l
    apply Filter.eventually_all.mpr
    intro i
    exact (hz l).continuousAt.eventually_ne (by rw [hzbase]; exact hzlam i)
  have hreg3 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ b l,(f b).eval (z t l) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro b
    apply Filter.eventually_all.mpr
    intro l
    exact ((f b).continuous.comp (hz l)).continuousAt.eventually_ne
      (by simp only [Function.comp_apply, hzbase]; exact hf0 b)
  have hreg : ∀ᶠ t in 𝓝 (0 : ℂ),
      (∀ l,z t l ≠ 0) ∧ (∀ l i,z t l ≠ lam i) ∧
        (∀ b l,(f b).eval (z t l) ≠ 0) :=
    hreg1.and (hreg2.and hreg3)
  obtain ⟨t,ht,⟨h1,h2,h3⟩,hRank⟩ := exists_nonzero_rank N hN hreg
  have h0 : N 0=repairMatrix M f lam beta (fun _ => z0) := by
    have he : z 0=(fun _ => z0) := funext hzbase
    simp only [N,he]
  rw [h0] at hRank
  refine ⟨z t,?_,h1,h2,h3,hRank⟩
  intro l k he
  apply hslope
  have hmul : t*slope l=t*slope k := add_left_cancel he
  exact mul_left_cancel₀ ht hmul

end Pole



end ResearchVerification.Friedland.RectH2.PoleFinitePerturbation
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments
variable {B L:Type}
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

end ResearchVerification.Friedland.RectH2.TriangularRightChart
end
