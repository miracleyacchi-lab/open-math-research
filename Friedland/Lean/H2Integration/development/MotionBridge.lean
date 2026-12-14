import SharedComplete


/-! Simultaneous rank conditions. Take the diagonal tests for the actual
shared labels first. On their common kernel the prescribed reader is
injective. Interpolate between this reader and the one of full stack
rank, preserving the prescribed columns. -/
namespace ResearchVerification.Friedland.RectH2.ProjectedOwners
open Matrix Module LocalParameters ActualPathBlocks WeightedMoments ActualSupportRank
  ActualGenericCompletion PolynomialRightChart RegularRightChart SharedWeightOpen
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {G H J I K W : Type} [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H] [Fintype I] [Fintype K] [Fintype W]
variable (s : G → ℕ) (t : H → ℕ)

theorem motion_fixed (F H:Reader s) (hf:Fixed s F) (hh:Fixed s H) (u:ℂ) :
    Fixed s ((1-u) • F+u • H) := by
  have e (o k c) (h₁ : F o k=c) (h₂ : H o k=c) :
      ((1-u) • F + u • H) o k=c := by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,h₁,h₂]
    ring
  exact ⟨fun o i => e _ _ _ (hf.1 o i) (hh.1 o i),
    fun o i => e _ _ _ (hf.2.1 o i) (hh.2.1 o i),
    fun o i => e _ _ _ (hf.2.2.1 o i) (hh.2.2.1 o i),
    fun o i => e _ _ _ (hf.2.2.2 o i) (hh.2.2.2 o i)⟩

variable (L : I → Matrix W (Input s) ℂ) (lam : I → ℂ)
    (T : (W × Input t → ℂ) →ₗ[ℂ] (K → ℂ))
    (C₀ : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K → ℂ))

def Separate (J : Type) (p : Param t → ℂ) : Prop :=
  ∃ (e : Nodes t ⊕ J ≃ Index s 1) (x : Index s 1 → ℂ) (k : I → Index s 1 → ℂ),
    Function.Injective x ∧ (∀ n,x n≠0) ∧ (∀ o,x (e (.inl o))=node t p o) ∧
    (∀ i n o,x n≠x (e (.inl o)) →
       (k i n-k i (e (.inl o)))/(x n-x (e (.inl o)))= -(k i n*(x (e (.inl o))-lam i)⁻¹)) ∧
    ∃ Q : MvPolynomial (Index s 1 × G) ℂ, Q≠0 ∧ ∀ a,MvPolynomial.eval a Q≠0 →
      ∃ (α : Index s 1 → G → ℂ) (V : Matrix (Index s 1) (Index s 1) ℂ) (F : Reader s),
        (∀ o g,α (e (.inl o)) g = a (e (.inl o),g)) ∧
        V*evaluation s 1 x α=1 ∧ Fixed s F ∧
        (∃ U:Reader s,Fixed s U ∧ (FiniteDeformation.stack (U*V) (U*V*diagonal x)).rank=2*Fintype.card (Output s)) ∧
        ∀ X : Residual s t,
          C₀ (∑ i,((F*V)*diagonal (k i)*columns s 1 x α)*X.val*actualPoleMoment t p (lam i)) =
          screened s t L lam T p X

theorem motion_lift
    (hpath : ∀ g h,s g-t h≤3*t h+1)
    (hC₀ : ∀ X,C₀ (paired s t X)=0)
    (hleft : ∀ p,MvPolynomial.eval p (jointRegular t lam)≠0 → Separate s t L lam T C₀ J p)
    (hdim : ∃ p : Param t → ℂ,MvPolynomial.eval p (jointRegular t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (screened s t L lam T p))≤Fintype.card (Nodes t)) :
    ∃ e : Nodes t ⊕ J ≃ Index s 1, ∀ own : Index s 1 → Bool,
      (∀ o : Nodes t,own (e (.inl o))=true) →
      PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s) (K:=Output t ⊕ Input t) own := by
  classical
  obtain ⟨p,hp,_,ell,hell⟩ := screen_tests s t L lam T 1 one_ne_zero hpath hdim
  obtain ⟨e,x,k,hx,hn,hxy₀,hl,Q,hQ,hopen⟩ := hleft p hp
  refine ⟨e,?_⟩
  intro own hown
  let d:Nodes t→Index s 1:= fun o => e (.inl o)
  have hxy:x ∘ d=node t p:= funext hxy₀
  let z := x ∘ e
  have hze : ∀ o,z (.inl o)=node t p o := hxy₀
  let R:= LinearMap.ker (screened s t L lam T p)
  let C:Nodes t→R →ₗ[ℂ] (G→ℂ) :=
    fun i => (canonicalColumns s t p i).comp R.subtype
  have hC:∀ X:R,(∀ i,ell i (C i X)=0)→X=0:= by
    intro X hX
    apply Subtype.ext
    exact hell X.val (LinearMap.mem_ker.mp X.property) hX
  let:Module.Free ℂ R:= Module.Free.of_divisionRing ℂ R
  obtain ⟨a,ha,hsep⟩:= exists_indexed_weights_with_open (E:=↥R) (G:=G) e
    (Module.finBasis ℂ R) C ell hC Q hQ

  obtain ⟨alpha,V,F,haα,hV',hf,⟨U,hu,hr⟩,hrows⟩ := hopen _ ha
  let a' : Alpha (Nodes t) J G → ℂ :=
    fun q => alpha (e q.1) q.2
  have heq (o : Nodes t) (g : G) :
      a' (.inl o,g)=a (.inl o,g) := by
    simpa only [Equiv.symm_apply_apply] using haα o g
  have hregular:= ((joint_iff t lam p).mp hp).1
  let W:= canonicalInverse t p
  let beta:= weight t p
  have hW:W*evaluation t 0 (x ∘ d) beta=1:= by
    rw [hxy]
    exact canonical_left_inverse t p hregular

  let D:=testLin (canonicalColumns s t p) a'
  let N:=LinearMap.ker D
  let A:=fun B:Reader s => FiniteDeformation.stack (B*V) (B*V*diagonal x)
  let M:Reader s → (↥N →ₗ[ℂ] (K→ℂ)):=fun B =>
    { toFun := fun Y => C₀ (∑ i,((B*V)*diagonal (k i)*columns s 1 x alpha)*
          Y.val.val*actualPoleMoment t p (lam i))
      map_add' := by
        intro Y Z
        simp only [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib,map_add]
      map_smul' := by
        intro c Y
        simp only [Submodule.coe_smul_of_tower,Matrix.mul_smul,Matrix.smul_mul,
          ← Finset.smul_sum,map_smul,RingHom.id_apply] }
  have hj:Function.Injective (M F):=by
    apply FiniteDeformation.injective_of_zero
    intro B hB
    let Y:=B.val
    have hR:screened s t L lam T p Y=0:=(hrows Y).symm.trans hB
    have ht:testLin (canonicalColumns s t p) a' Y=0:=LinearMap.mem_ker.mp B.property
    let y : R := ⟨Y,LinearMap.mem_ker.mpr hR⟩
    have hy : y=0 := by
      apply hsep y
      intro i
      have hh : testLin C a' y i=0 := congrFun ht i
      simpa only [testLin,LinearMap.coe_mk,AddHom.coe_mk,heq] using hh
    exact Subtype.ext (congrArg Subtype.val hy)
  obtain ⟨c,hc,hj'⟩:=CrossOpen.compatible (A U) (A F) (M U) (M F) hj
  let B:Reader s:=(1-c) • U+c • F
  obtain ⟨h0,h1,hm,h2⟩:=motion_fixed s U F hu hf c
  have hb:(A B).rank=2*Fintype.card (Output s):=by
    have he:A B=(1-c) • A U+c • A F:=by
      unfold A B
      simp only [Matrix.add_mul,Matrix.smul_mul]
      ext i j
      cases i <;> rfl
    refine le_antisymm ((Matrix.rank_le_card_height _).trans ?_) ?_
    · rw [Fintype.card_sum,two_mul]
    · rw [he,← hr];exact hc
  have hM:M B=(1-c) • M U+c • M F:=by
    apply LinearMap.ext
    intro Y
    simp only [M,B,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.coe_mk,
      AddHom.coe_mk,Matrix.add_mul,Matrix.smul_mul,Finset.sum_add_distrib,
      ← Finset.smul_sum,map_add,map_smul]
  rw [← hM] at hj'
  apply PoleRepairLift.spans_of_mixed_poles s t own d hown x hx hn
    alpha beta V W hV' hW B h0 h1 hm h2 hb lam k hl C₀ hC₀ _
    (fun a b he => Sum.inl.inj (e.injective he))
  intro X hX hRepair hdiag
  let Y:Residual s t:= ⟨X,LinearMap.mem_ker.mpr hX⟩
  have ht : testLin (canonicalColumns s t p) a' Y=0 := by
    funext o
    change testLin (canonicalColumns s t p) a' Y o=0
    rw [← JointEvaluationChart.shared_diagonal s t p z hze
      ((regular_iff t p).mp hregular).1 a' Y o]
    rw [← ResidualFactorization.diagonal_reindex s t e z a' W X o]
    have hz : z ∘ e.symm = x := by funext n; simp [z]
    have ha' : LeftRankOpen.leftAlpha s e a' = alpha := by
      funext n g
      simp [LeftRankOpen.leftAlpha,a']
    rw [hz,ha']
    exact hdiag o

  let b:N:=⟨Y,LinearMap.mem_ker.mpr ht⟩
  have he:M B b=0:=by
    have hnode (o:Nodes t):x (d o)=node t p o:=hxy₀ o
    simp only [hxy,hnode] at hRepair
    exact hRepair
  have hz:b=0:=hj' (he.trans (map_zero _).symm)
  exact congrArg (fun v:↥N => v.val.val) hz
#print axioms motion_lift
end
end ResearchVerification.Friedland.RectH2.ProjectedOwners

/-! The exact positive-quotient parent with the separated rank conditions.
Only equal-floor positive residuals need the new reader perturbation. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector LocalPathWitness
  PolynomialRightChart ActualSupportRank ActualGenericCompletion ProjectedOwners
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 7800


def MovingChart (d a g B D q p : ℕ) : Prop :=
  let s:=OrderedPathWitness.balanced d a g
  let t:=OrderedPathWitness.balanced d B D
  ∃ (w : ℕ) (L : Fin w → Matrix (Output s) (Input s) ℂ) (lam : Fin w → ℂ),
    (∀ u,MvPolynomial.eval u (jointRegular t lam)≠0 →
      Separate s t L lam (screen d a g B D) (detect d a g B D) (Fin (q-p)) u) ∧
    ∃ u,MvPolynomial.eval u (jointRegular t lam)≠0 ∧
      a*D ≤ Module.finrank ℂ (LinearMap.range
        ((screened s t L lam (screen d a g B D) u).comp (coords d a g B D).toLinearMap)) + p

theorem moving_partial_lift (d a g B D b T q p : ℕ)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (H:MovingChart d a g B D q p) : Witness b T q p := by
  classical
  let s:= balanced d a g
  let t:= balanced d B D
  have hq':Fintype.card (Index s 1)=q:= by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp':Fintype.card (Index t 0)=p:= by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT':Fintype.card (Output t ⊕ Input t)=T:= by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  obtain ⟨w,L,lam,hleft,u,hu,hr⟩:= H
  have hc : ∀ i j,s i - t j ≤ 3*t j+1 := by
    intro i j
    have hi:= (balanced_bounds d a g i).2
    have hj:= (balanced_bounds d B D j).1
    unfold s t
    omega
  have hd : Module.finrank ℂ
      (LinearMap.ker (screened s t L lam (screen d a g B D) u)) ≤ Fintype.card (Nodes t) := by
    let f:=screened s t L lam (screen d a g B D) u
    have hdim:=f.finrank_range_add_finrank_ker
    have hk:Module.finrank ℂ (Residual s t)=a*D := dim d a g B D
    have hr' : a*D ≤ Module.finrank ℂ (LinearMap.range f) + p := by
      refine hr.trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) p)
      exact LinearMap.range_comp_le_range _ _
    change Module.finrank ℂ (LinearMap.ker f) ≤ Fintype.card (Index t 0)
    rw [hp']
    omega
  obtain ⟨e,h⟩ := motion_lift s t L lam (screen d a g B D) (detect d a g B D)
    hc detect_zero hleft ⟨u,hu,hd⟩
  let own:Index s 1→Bool :=
    (leftOwner (R:=Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hs:= h own (by intro i; simp [own,leftOwner])
  let ep:Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p) = Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp'])
  let eR:Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr:= reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ:Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb'])
  let eK:Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT'])
  exact reindex_axes eJ eK _ hr
#print axioms moving_partial_lift
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank OrderedPathWitness
  PolynomialRightChart RegularRightChart ActualGenericCompletion ProjectedOwners
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300
variable {d a g b e w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

def LooseFits (j:ℕ) (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) : Prop :=
  ∃ (idx:Nodes T ⊕ Fin j ≃ Index S 1) (x:Index S 1→ℂ) (k:Fin w→Index S 1→ℂ),
    Function.Injective x ∧ (∀ n,x n≠0) ∧ (∀ o,x (idx (.inl o))=node T p o) ∧
    (∀ i,∃ v,∀ n,k i n*(x n-lam i)=v) ∧
    ∃ Q : MvPolynomial (Index S 1 × (Fin a ⊕ Fin g)) ℂ,Q≠0 ∧ ∀ y,MvPolynomial.eval y Q≠0 →
      ∃ (α:Index S 1→(Fin a ⊕ Fin g)→ℂ) (V:Matrix (Index S 1) (Index S 1) ℂ) (F:Reader S),
        (∀ o i,α (idx (.inl o)) i=y (idx (.inl o),i)) ∧
        V*evaluation S 1 x α=1 ∧ Fixed S F ∧
        (∃ U:Reader S,Fixed S U ∧ (FiniteDeformation.stack (U*V) (U*V*diagonal x)).rank=2*Fintype.card (Output S)) ∧
        ∀ i,leftFactor (lam i) ((F*V)*diagonal (k i)*columns S 1 x α) = M i

theorem separate_of_loose (j:ℕ) (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) (hp:MvPolynomial.eval p (jointRegular T lam)≠0)
    (h:LooseFits j lam M p) :
    Separate S T (fun i => model d (lam i) (M i)) lam (screen d a g b e) (detect d a g b e)
      (Fin j) p := by
  obtain ⟨idx,x,k,hx,hn,hxy,hk,Q,hQ,hf⟩:=h
  refine ⟨idx,x,k,hx,hn,hxy,?_,Q,hQ,?_⟩
  · intro i n o he
    have hw:=((regularPole_iff T p (lam i)).mp (((joint_iff T lam p).mp hp).2 i)).2 o
    obtain ⟨v,hv⟩:=hk i
    exact chord _ _ _ _ _ (by rw [hxy];exact hw) he ((hv n).trans (hv _).symm)
  · intro y hy
    obtain ⟨α,V,F,ha,hv,hF,hr,hM⟩:=hf y hy
    exact ⟨α,V,F,ha,hv,hF,hr,actual_response lam M p hp x α V F hn hv hF k hk hM⟩

def LooseFactors (d a g b e q p:ℕ) : Prop :=
  let t:=OrderedPathWitness.balanced d b e
  ∃ (w:ℕ) (lam:Fin w→ℂ) (M:Fin w→Matrix (Fin g) (Fin a) ℂ),
    (∀ u,MvPolynomial.eval u (jointRegular t lam)≠0 → LooseFits (q-p) lam M u) ∧
    ∃ u,MvPolynomial.eval u (jointRegular t lam)≠0 ∧
      a*e≤Module.finrank ℂ (LinearMap.range (response lam M u))+p

theorem moving_of_loose (q p:ℕ) (h:LooseFactors d a g b e q p) : MovingChart d a g b e q p := by
  obtain ⟨m,lam,M,hl,u,hu,hr⟩:=h
  refine ⟨m,fun i => model d (lam i) (M i),lam,fun v hv =>
    separate_of_loose (q-p) lam M v hv (hl v hv),u,hu,?_⟩
  rw [model_response lam M u hu]
  exact hr
#print axioms separate_of_loose
#print axioms moving_of_loose
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity
  FourierPoles Chain
set_option maxHeartbeats 5500000
set_option maxRecDepth 7800

def LooseOpposite : Prop := ∀ d a g B D p:ℕ, 0<d → 0<g → 3*a<4*g →
  p=3*((d+1)*a+d*g)+2*(a+g) → p=3*((d+1)*B+d*D)+(B+D) →
  0<a → 0<B → 0<D → a*D≤g*B+p →
  ((a<g ∧ B<D ∧ a*B+p<a*D) ∨ (g<a ∧ D<B ∧ g*D+p<a*D)) →
  LooseFactors d a g B D p p


theorem positive_moving_block (h:LooseOpposite) (d a g B D b T p:ℕ)
    (hd:0<d) (hg:0<g) (hr:3*a<4*g) (he:0<D)
    (hq:p=3*((d+1)*a+d*g)+2*(a+g))
    (hb':b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (hs:0≤slack b T p p) : Witness b T p p := by
  by_cases ht:a*D≤min a g*min D B+p
  · exact partial_lift d a g B D b T p p hq hb' hp hT
      (singleton_chart d a g B D p hq hp ht)
  have hcap:=common_budget d a g B D b T p p hq hb' hp hT hs
  have ha:0<a:=by
    by_contra! hu
    simp [show a=0 by omega] at ht
  have hb:0<B:=by
    by_contra! hu
    rw [show B=0 by omega,mul_zero,zero_add] at hcap
    omega
  apply moving_partial_lift d a g B D b T p p hq hb' hp hT
  apply moving_of_loose
  apply h d a g B D p hd hg hr hq hp ha hb he hcap
  rcases le_total a g with hag|hag <;> rcases le_total D B with hdb|hdb
  · rw [min_eq_left hag,min_eq_left hdb] at ht
    omega
  · rw [min_eq_left hag,min_eq_right hdb] at ht
    left
    refine ⟨lt_of_le_of_ne hag ?_,lt_of_le_of_ne hdb ?_,by omega⟩
    · intro heq
      rw [heq] at ht hcap
      exact ht hcap
    · intro heq
      rw [heq] at ht
      omega
  · rw [min_eq_right hag,min_eq_left hdb] at ht
    right
    refine ⟨lt_of_le_of_ne hag ?_,lt_of_le_of_ne hdb ?_,by omega⟩
    · intro heq
      rw [heq] at ht
      omega
    · intro heq
      rw [heq] at ht hcap
      exact ht hcap
  · rw [min_eq_right hag,min_eq_right hdb] at ht
    exact (ht hcap).elim

theorem positive_by_motion (small:LooseOpposite) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  intro b c hb _ hc r u k R J h
  obtain ⟨hs,he,_,hd⟩:=h
  obtain ⟨_,hk,_,hJ,hq,hb',hp,hc',_,hS⟩:=global_path_parameters b c hb (by omega) hc
  change 0<k at hk
  change 0<J at hJ
  change r=3*u+2*k at hq
  change r=3*R+J at hp
  change BoundedWitness b c r
  rcases le_or_gt (4*(k-u%k)) (3*(u%k)) with h|h
  · exact extra_split extra_done b c hb hs hc h
  apply bounded_of_complex
  apply full_owner_witness

  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hJ
  apply positive_moving_block small (u/k) (u%k) (k-u%k) (R%J) (J-R%J) b c r hd
    (Nat.sub_pos_of_lt (Nat.mod_lt u hk)) h (Nat.sub_pos_of_lt (Nat.mod_lt R hJ))
    _ _ _ _ hS
  · rw [hl',hl];exact hq
  · rw [hl',hl];exact hb'
  · rw [he,ht',ht];exact hp
  · rw [he,ht',ht];exact hc'

theorem rect_from_motion (h:LooseOpposite) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 :=
  rect_after_strip.mpr ⟨lower_by_extra extra_done,positive_by_motion h⟩
#print axioms rect_from_motion
end ResearchVerification.Friedland.RectH2.CommonFloor
