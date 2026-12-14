import ScreenTests

/-! The fixed projection is applied before the owner tests. The test
    weights may be pinned away from the shared labels. -/
namespace ResearchVerification.Friedland.RectH2.ProjectedOwners
open Matrix Module LocalParameters ActualPathBlocks WeightedMoments ActualSupportRank
  ActualGenericCompletion PolynomialRightChart RegularRightChart SharedWeightOpen
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {G H J I K W : Type} [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H] [Fintype I] [Fintype K] [Fintype W]
variable (s : G → ℕ) (t : H → ℕ)
abbrev Reader := Matrix (Output s) (Index s 1) ℂ
def Fixed (F : Reader s) : Prop :=
  (∀ o i,F o (colIndex s 1 i)=0) ∧
  (∀ o i,F o (oneIndex s 1 i)=0) ∧
  (∀ o i,F o (rowIndex s 1 (low s i))=if o=low s i then 1 else 0) ∧
  (∀ o i,F o (rowIndex s 1 (high s i))=if o=high s i then 1 else 0)

variable (L : I → Matrix W (Input s) ℂ) (lam : I → ℂ)
    (T : (W × Input t → ℂ) →ₗ[ℂ] (K → ℂ))
    (C₀ : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K → ℂ))

def Realize (J : Type) (p : Param t → ℂ) : Prop :=
  ∃ (e : Nodes t ⊕ J ≃ Index s 1) (x : Index s 1 → ℂ) (k : I → Index s 1 → ℂ),
    Function.Injective x ∧ (∀ n,x n≠0) ∧ (∀ o,x (e (.inl o))=node t p o) ∧
    (∀ i n o,x n≠x (e (.inl o)) →
       (k i n-k i (e (.inl o)))/(x n-x (e (.inl o)))= -(k i n*(x (e (.inl o))-lam i)⁻¹)) ∧
    ∃ Q : MvPolynomial (Index s 1 × G) ℂ, Q≠0 ∧ ∀ a,MvPolynomial.eval a Q≠0 →
      ∃ (α : Index s 1 → G → ℂ) (V : Matrix (Index s 1) (Index s 1) ℂ) (F : Reader s),
        (∀ o g,α (e (.inl o)) g = a (e (.inl o),g)) ∧
        V*evaluation s 1 x α=1 ∧ Fixed s F ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=2*Fintype.card (Output s) ∧
        ∀ X : Residual s t,
          C₀ (∑ i,((F*V)*diagonal (k i)*columns s 1 x α)*X.val*actualPoleMoment t p (lam i)) =
          screened s t L lam T p X

theorem owner_lift
    (hpath : ∀ g h,s g-t h≤3*t h+1)
    (hC₀ : ∀ X,C₀ (paired s t X)=0)
    (hleft : ∀ p,MvPolynomial.eval p (jointRegular t lam)≠0 → Realize s t L lam T C₀ J p)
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

  obtain ⟨alpha,V,F,haα,hV',⟨h0,h1,hm,h2⟩,hr,hrows⟩ := hopen _ ha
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
  apply PoleRepairLift.spans_of_mixed_poles s t own d hown x hx hn
    alpha beta V W hV' hW F h0 h1 hm h2 hr lam k hl C₀ hC₀ _
    (fun a b he => Sum.inl.inj (e.injective he))
  intro X hX hRepair hdiag
  let Y:Residual s t:= ⟨X,LinearMap.mem_ker.mpr hX⟩
  have hR : screened s t L lam T p Y = 0 := by
    rw [← hrows]
    have hnode (o : Nodes t) : x (d o)=node t p o := hxy₀ o
    simp only [hxy,hnode] at hRepair
    exact hRepair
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
  let y : R := ⟨Y,LinearMap.mem_ker.mpr hR⟩
  have hy : y=0 := by
    apply hsep y
    intro i
    have hh : testLin C a' y i=0 := congrFun ht i
    simpa only [testLin,LinearMap.coe_mk,AddHom.coe_mk,heq] using hh
  exact congrArg (fun v:R => v.val.val) hy
#print axioms owner_lift
end
end ResearchVerification.Friedland.RectH2.ProjectedOwners
