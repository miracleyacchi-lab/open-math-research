import Multi

section
namespace ResearchVerification.Friedland.RectH2.PoleRepairLift

open Matrix WeightedMoments ActualPathBlocks ActualNormalProjection
open scoped BigOperators
variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

/-- One tangent direction from all poles, with a common set of factors. -/
theorem spans_of_free_poles (s : G → ℕ) (t : H → ℕ)
    (own : Index s 1 → Bool) (d : Index t 0 → Index s 1)
    (hown : ∀ o,own (d o)=true)
    (x : Index s 1 → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (alpha : Index s 1 → G → ℂ) (beta : Index t 0 → H → ℂ)
    (V : Matrix (Index s 1) (Index s 1) ℂ)
    (W : Matrix (Index t 0) (Index t 0) ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hW : W*evaluation t 0 (x ∘ d) beta=1)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (h0 : ∀ o i,F o (colIndex s 1 i)=0)
    (h1 : ∀ o i,F o (oneIndex s 1 i)=0)
    (hm : ∀ o i,F o (rowIndex s 1 (low s i))=if o=low s i then 1 else 0)
    (h2 : ∀ o i,F o (rowIndex s 1 (high s i))=if o=high s i then 1 else 0)
    (hr : (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s))
    {I : Type} [Fintype I] (lam : I → ℂ) (hl : ∀ i n,x n≠lam i)
    {K : Type} [Fintype K]
    (C0 : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K → ℂ))
    (hCA : ∀ X,C0 (paired s t X)=0)
    (hsep : ∀ X : Matrix (Input s) (Output t) ℂ,paired s t X=0 →
      C0 (∑ i, ((F*V)*diagonal (fun n => (x n-lam i)⁻¹)*columns s 1 x alpha)*X*
        (projection t 0 W*diagonal (fun o => (x (d o)-lam i)⁻¹)*
          columns t 0 (x ∘ d) beta))=0 →
      (∀ o,(columns s 1 x alpha*X*projection t 0 W) (d o) o=0) → X=0)
    (hd : Function.Injective d) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own := by
  classical
  apply spans_of_free_direction_chart s t own d hown x hx hn alpha beta V W
    hV hW F h0 h1 hm h2
    hr (fun n => ∑ i, (x n-lam i)⁻¹) C0 hCA ?_ hd
  intro X hX hp hdiag
  let A := columns s 1 x alpha
  let B := projection t 0 W
  let y := x ∘ d
  have hcoinc (n : Index s 1) (o : Index t 0) (he : x n=y o) :
      (A*X*B) n o=0 := by
    have hno : n=d o := hx he
    rw [hno]
    exact hdiag o
  have hsum (U : Finset I) :
      (F*V)*dividedWeight d x (fun n => ∑ i ∈ U,(x n-lam i)⁻¹)
        (A*X*B)*columns t 0 y beta =
        -(∑ i ∈ U, ((F*V)*diagonal (fun n => (x n-lam i)⁻¹)*A)*X*
          (B*diagonal (fun o => (y o-lam i)⁻¹)*columns t 0 y beta)) := by
    induction U using Finset.induction_on with
    | empty =>
      have hz : dividedWeight d x (fun _ => 0) (A*X*B)=0 := by
        ext n o
        simp [dividedWeight]
      simp [hz]
    | @insert i U hi ih =>
      simp only [Finset.sum_insert hi]
      have hadd : dividedWeight d x (fun n => (x n-lam i)⁻¹+∑ j ∈ U,(x n-lam j)⁻¹)
          (A*X*B) = dividedWeight d x (fun n => (x n-lam i)⁻¹) (A*X*B)+
            dividedWeight d x (fun n => ∑ j ∈ U,(x n-lam j)⁻¹) (A*X*B) := by
        simpa only [one_mul,one_smul] using divided_direction_add d x
          (fun n => (x n-lam i)⁻¹) (fun n => ∑ j ∈ U,(x n-lam j)⁻¹) 1 (A*X*B)
      have hpole : dividedWeight d x (fun n => (x n-lam i)⁻¹) (A*X*B)=
          -RationalPoleProjection.poleWeight x y (lam i) (A*X*B) :=
        RationalPoleProjection.divided_pole_weight x y (lam i) (A*X*B) (hl i)
          (fun o => hl i (d o)) hcoinc
      rw [hadd,Matrix.mul_add,Matrix.add_mul,ih,hpole,Matrix.mul_neg,Matrix.neg_mul,
        RationalPoleProjection.project_pole (F*V) A X B (columns t 0 y beta) x y (lam i),
        neg_add]
  change C0 ((F*V)*dividedWeight d x (fun n => ∑ i, (x n-lam i)⁻¹)
    (A*X*B)*columns t 0 y beta)=0 at hp
  rw [hsum,map_neg,neg_eq_zero] at hp
  exact hsep X hX hp hdiag

end ResearchVerification.Friedland.RectH2.PoleRepairLift
end

section
namespace ResearchVerification.Friedland.RectH2.AlignedSingleProduct

open Matrix Module LocalParameters ActualPathBlocks
open WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart RegularRightChart SharedWeightOpen
open scoped BigOperators
variable {A G B D J I : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype J] [Fintype I]

local notation "s" => (binaryLength (A:=A) (G:=G))
local notation "t" => (binaryLength (A:=B) (G:=D))

theorem extend_joint_nodes (p : Param t → ℂ) (lam : I → ℂ)
    (hinj : Function.Injective lam) (hlam : ∀ i, lam i≠0)
    (hp : MvPolynomial.eval p (jointRegular t lam)≠0) :
    ∃ z : Nodes t ⊕ J → ℂ, Function.Injective z ∧
      (∀ i,z i≠0) ∧ (∀ j i,z i≠lam j) ∧ (∀ i,z (.inl i)=node t p i) := by
  classical
  obtain ⟨hr,ha⟩ := (joint_iff t lam p).mp hp
  have hl (j : I) := ((regularPole_iff t p (lam j)).mp (ha j)).2
  obtain ⟨hn,hi,_⟩ := (regular_iff t p).mp hr
  let u : Nodes t ⊕ I → ℂ := Sum.elim (node t p) lam
  have hu : Function.Injective u := by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (hi hab)
    · exact (hl b a hab).elim
    · exact (hl a b hab.symm).elim
    · exact congrArg Sum.inr (hinj hab)
  have hun (i : Nodes t ⊕ I) : u i≠0 := by
    cases i with
    | inl i => exact hn i
    | inr i => exact hlam i
  obtain ⟨v,hv,hvn,hve⟩ := JointEvaluationChart.extend_nodes (J:=J) u hu hun
  let emb : Nodes t ⊕ J → (Nodes t ⊕ I) ⊕ J :=
    Sum.elim (fun i => .inl (.inl i)) Sum.inr
  have he : Function.Injective emb := by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hab))
    · cases hab
    · cases hab
    · exact congrArg Sum.inr (Sum.inr.inj hab)
  refine ⟨v ∘ emb,hv.comp he,fun i => hvn (emb i),?_,?_⟩
  · intro j i hi'
    have hEq : v (emb i)=v (.inl (.inr j)) := hi'.trans (hve (.inr j)).symm
    have hh := hv hEq
    rcases i with i|i <;> cases hh
  · intro i
    exact hve (.inl i)

/-- Simultaneous realization at fixed nodes. Only positive-length paths
have prescribed row indices. The length-zero rows remain free. -/
def LeftOpen (L : I → Matrix G (Input s) ℂ) (lam : I → ℂ) : Prop :=
  ∀ x : Index s 1 → ℂ, Function.Injective x → (∀ n, x n≠0) →
    (∀ i n, x n ≠ lam i) →
    ∃ Q : MvPolynomial (Index s 1 × (A ⊕ G)) ℂ, Q ≠ 0 ∧
    ∀ a : Index s 1 × (A ⊕ G) → ℂ, MvPolynomial.eval a Q ≠ 0 →
    let alpha : Index s 1 → A ⊕ G → ℂ := fun n g => a (n,g)
    ∃ V : Matrix (Index s 1) (Index s 1) ℂ,
    ∃ F : Matrix (Output s) (Index s 1) ℂ,
      V*evaluation s 1 x alpha=1 ∧
      (∀ o i,F o (colIndex s 1 i)=0) ∧
      (∀ o i,F o (oneIndex s 1 i)=0) ∧
      (∀ o i,F o (rowIndex s 1 (low s i))=if o=low s i then 1 else 0) ∧
      (∀ o i,F o (rowIndex s 1 (high s i))=if o=high s i then 1 else 0) ∧
      (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=2*Fintype.card (Output s) ∧
      ∀ i g k, ((F*V)*diagonal (fun n => (x n-lam i)⁻¹)*columns s 1 x alpha)
        (lowOutput (A:=A) g) k=L i g k

set_option maxHeartbeats 2400000 in
theorem spans_of_joint_chart
    (L : I → Matrix G (Input s) ℂ) (lam : I → ℂ)
    (hinj : Function.Injective lam) (hlam : ∀ i,lam i≠0)
    (hleft : LeftOpen L lam)
    (hdim : ∃ p : Param t → ℂ,MvPolynomial.eval p (jointRegular t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair s t L lam p))≤ Fintype.card (Nodes t))
    (e : Nodes t ⊕ J ≃ Index s 1)
    (own : Index s 1 → Bool) (hown : ∀ o : Nodes t,own (e (.inl o))=true) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own := by
  classical
  have hpath : ∀ g h,s g-t h≤3*t h+1 := by
    intro g h
    cases g <;> cases h <;> simp [binaryLength]
  obtain ⟨p,hp,ell,hell⟩ := joint_tests s t L lam hpath hdim
  obtain ⟨z,hzi,hzn,hzl,hze⟩ := extend_joint_nodes (J:=J) p lam hinj hlam hp
  let x : Index s 1 → ℂ := z ∘ e.symm
  let d : Nodes t → Index s 1 := fun o => e (.inl o)
  have hx : Function.Injective x := hzi.comp e.symm.injective
  have hn : ∀ n,x n≠0 := fun n => hzn (e.symm n)
  have hl : ∀ i n,x n≠lam i := fun i n => hzl i (e.symm n)
  have hxy : x ∘ d=node t p := by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply] using hze o
  obtain ⟨Q,hQ,hopen⟩ := hleft x hx hn hl
  let K := LinearMap.ker (jointRepair s t L lam p)
  let C : Nodes t → K →ₗ[ℂ] (A ⊕ G → ℂ) :=
    fun i => (canonicalColumns s t p i).comp K.subtype
  have hC : ∀ X : K,(∀ i,ell i (C i X)=0) → X=0 := by
    intro X hX
    apply Subtype.ext
    exact hell X.val (LinearMap.mem_ker.mp X.property) hX
  let : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  obtain ⟨a,ha,hsep⟩ := exists_indexed_weights_with_open (E:=↥K) (G:=A ⊕ G) e
    (Module.finBasis ℂ K) C ell hC Q hQ
  obtain ⟨V,F,hV,h0,h1,hm,h2,hr,hM⟩ := hopen _ ha
  let alpha := LeftRankOpen.leftAlpha s e a
  have hV' : V*evaluation s 1 x alpha=1 := hV
  let P := fun i => (F*V)*diagonal (fun n => (x n-lam i)⁻¹)*columns s 1 x alpha
  have hP (i : I) (g : G) (k : Input s) :
      P i (lowOutput (A:=A) g) k=L i g k := hM i g k
  let C0 : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (G × Input t → ℂ) := {
    toFun := fun Y q => Y (lowOutput (A:=A) q.1) q.2
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hCA (X : Matrix (Input s) (Output t) ℂ) : C0 (paired s t X)=0 := by
    funext q
    rcases q with ⟨g,⟨k,j⟩⟩
    rcases k with k|k
    · have hj : j=(0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      subst j
      exact floor_zero_cokernel_entry X g k
    · exact Fin.elim0 j
  have hregular := ((joint_iff t lam p).mp hp).1
  let W := canonicalInverse t p
  let beta := weight t p
  have hW : W*evaluation t 0 (x ∘ d) beta=1 := by
    rw [hxy]
    exact canonical_left_inverse t p hregular
  apply PoleRepairLift.spans_of_free_poles s t own d hown x hx hn
    alpha beta V W hV' hW F h0 h1 hm h2 hr lam hl C0 hCA _
    (fun a b he => Sum.inl.inj (e.injective he))
  intro X hX hRepair hdiag
  let Y : Residual s t := ⟨X,LinearMap.mem_ker.mpr hX⟩
  have hR : jointRepair s t L lam p Y=0 := by
    rw [← hRepair]
    change jointRepair s t L lam p Y =
      C0 (∑ i,P i*X*(projection t 0 W*diagonal (fun o => ((x ∘ d) o-lam i)⁻¹)*
        columns t 0 (x ∘ d) beta))
    rw [hxy,map_sum,jointRepair,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    funext q
    change (L i*X*actualPoleMoment t p (lam i)) q.1 q.2 =
      (P i*X*actualPoleMoment t p (lam i)) (lowOutput (A:=A) q.1) q.2
    rw [Matrix.mul_assoc (P i) X, Matrix.mul_assoc (L i) X]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun v : ℂ => v * (X*actualPoleMoment t p (lam i)) k q.2) (hP i q.1 k).symm
  let YK : K := ⟨Y,LinearMap.mem_ker.mpr hR⟩
  have hY : YK=0 := by
    apply hsep YK
    intro o
    change testLin (canonicalColumns s t p) a Y o=0
    rw [← JointEvaluationChart.shared_diagonal s t p z hze
      ((regular_iff t p).mp hregular).1 a Y o]
    rw [← ResidualFactorization.diagonal_reindex s t e z a W X o]
    exact hdiag o
  have hY0 : Y=0 := congrArg Subtype.val hY
  exact congrArg Subtype.val hY0

end ResearchVerification.Friedland.RectH2.AlignedSingleProduct
end

section
namespace ResearchVerification.Friedland.RectH2.JointWitness

open WeightedMoments LocalParameters PartialTangent DenseSupportWitness OrderedPathWitness
  BinaryDetector DirectCapacity SelectedPole AlignedSingleProduct
  PolynomialRightChart ActualGenericCompletion ActualSupportRank Module

/-- Two geometric inputs on the actual factors, before choosing the shared tests. -/
def Data (a g u d : ℕ) : Prop :=
  let s : Fin a ⊕ Fin g → ℕ := binaryLength
  let t : Fin u ⊕ Fin d → ℕ := binaryLength
  ∃ n : ℕ, ∃ lam : Fin n → ℂ, Function.Injective lam ∧ (∀ i,lam i≠0) ∧
  ∃ L : Fin n → Matrix (Fin g) (Input s) ℂ,
    LeftOpen L lam ∧
    ∃ p : Param t → ℂ,MvPolynomial.eval p (jointRegular t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair s t L lam p))≤ Fintype.card (Nodes t)

theorem of_data (a g u d b T q p : ℕ)
    (hpq : p≤q)
    (hq : q=5*a+2*g) (hb : b=3*a+g)
    (hp : p=4*u+d) (hT : T=3*u+d)
    (hdata : Data a g u d) : Witness b T q p := by
  classical
  let s : Fin a ⊕ Fin g → ℕ := AlignedSingleProduct.binaryLength
  let t : Fin u ⊕ Fin d → ℕ := AlignedSingleProduct.binaryLength
  have hs : (∑ i : Fin a ⊕ Fin g,s i)=a := by
    simp [s,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have ht : (∑ i : Fin u ⊕ Fin d,t i)=u := by
    simp [t,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have hq' : Fintype.card (Index s 1)=q := by
    rw [UnequalFloorWitness.index_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hp' : Fintype.card (Index t 0)=p := by
    rw [UnequalFloorWitness.index_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hb' : Fintype.card (Output s ⊕ Input s)=b := by
    rw [UnequalFloorWitness.factor_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hT' : Fintype.card (Output t ⊕ Input t)=T := by
    rw [UnequalFloorWitness.factor_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hc : Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p))=
      Fintype.card (Index s 1) := by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp',hq']
    omega
  let e : PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own : Index s 1 → Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o : PolynomialRightChart.Nodes t) : own (e (.inl o))=true := by
    simp [own,leftOwner]
  obtain ⟨_,lam,hinj,hlam,L,hleft,hdim⟩ := hdata
  have hspan := spans_of_joint_chart L lam hinj hlam hleft hdim e own hown
  let ep : Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p)=Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp'])
  let eR : Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels : own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)) := by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hspan' := reindex_labels eR own hspan
  rw [hlabels] at hspan'
  let eJ : Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb'])
  let eK : Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT'])
  exact LocalPathWitness.reindex_axes eJ eK _ hspan'

def Available (b T q p : ℕ) : Prop :=
  Data (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat

theorem of_available (b T q p : ℕ) (hpq : p≤q)
    (ha : 0 < A b q) (hg : 0 ≤ G b q) (hu : 0 ≤ B T p) (hd : 0 ≤ D T p)
    (h : Available b T q p) : Witness b T q p := by
  obtain ⟨hq,hb,hp,hT,_⟩ := signed_identities b T q p
  exact of_data (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat
    b T q p hpq (by omega) (by omega) (by omega) (by omega) h

theorem full (b c : ℕ) (hb : 5≤b) (hs : b+2≤c) (hc : c<2*(b-1))
    (h : Short b c) (hdata : Available b c (expected b c) (expected b c)) :
    ComplexWitness b c (expected b c) := by
  obtain ⟨hu,hk,hR,hJ,hq,hb',hp,hT,_,_⟩ := global_path_parameters b c hb hs hc
  unfold Short at h
  dsimp only at h
  apply full_owner_witness
  refine of_available b c _ _ le_rfl ?_ ?_ ?_ ?_ hdata
  · unfold A leftU
    omega
  · unfold G leftK A leftU leftL
    omega
  · unfold B rightR
    omega
  · unfold D rightJ B rightV rightR
    omega

theorem exact_of_joint
    (higher : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c → EqualResidual b c → OverCapacity b c →
      ¬ Short b c → ComplexWitness b c (expected b c))
    (binary : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c → EqualResidual b c → OverCapacity b c →
      Short b c → expected b c < cost b c (expected b c) (expected b c) →
      Available b c (expected b c) (expected b c))
    (narrow : ∀ b T q p : ℕ, NarrowChart b T q p →
       Unbalanced T p → (p:ℤ)<a0 b q*D T p → Available b T q p) : H2Exact := by
  apply exact_of_product_gates
  · intro b c hb hs hc hn h₁ h₂ h₃ h₄
    by_cases hz : Short b c
    · exact full b c hb (by omega) hc hz (binary b c hb hs hc hn h₁ h₂ h₃ hz (h₄ hz))
    · exact higher b c hb hs hc hn h₁ h₂ h₃ hz
  · intro b T q p h hu h₁
    exact of_available b T q p h.owners_le h.left_pos h.positive_G.le hu.1.le hu.2.2.1.le
      (narrow b T q p h hu h₁)

end ResearchVerification.Friedland.RectH2.JointWitness
end
