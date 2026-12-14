import MixedChord

section
namespace ResearchVerification.Friedland.RectH2.AlignedSingleProduct
open Matrix Module LocalParameters ActualPathBlocks
open WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart RegularRightChart SharedWeightOpen
open scoped BigOperators
variable {A G B D J I:Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype I]

/-- On the shared rows the coefficients are completely free. Off the
    diagonal they may be pinned, as required at the extra donor labels. -/
def RealizeLeft (J : Type)
    (L:I→Matrix G (Input (binaryLength (A:=A) (G:=G))) ℂ) (lam:I→ℂ)
    (y : Nodes (binaryLength (A:=B) (G:=D)) → ℂ) : Prop :=
  let s : A ⊕ G → ℕ := binaryLength
  let t : B ⊕ D → ℕ := binaryLength
  ∃ (e : Nodes t ⊕ J ≃ Index s 1) (x : Index s 1 → ℂ) (k : I → Index s 1 → ℂ),
    Function.Injective x ∧ (∀ n,x n≠0) ∧ (∀ o,x (e (.inl o))=y o) ∧
    (∀ i n o,x n≠x (e (.inl o)) →
       (k i n-k i (e (.inl o)))/(x n-x (e (.inl o)))= -(k i n*(x (e (.inl o))-lam i)⁻¹)) ∧
    ∃ Q : TriangularLeftChart.FieldPoly A G, Q≠0 ∧ ∀ a,MvPolynomial.eval a Q≠0 →
      ∃ (α : Index s 1 → A ⊕ G → ℂ) (V : Matrix (Index s 1) (Index s 1) ℂ)
          (H : TriangularLeftChart.Reader A G),
        (∀ o g,α (e (.inl o)) g = a (e (.inl o),g)) ∧
        V*evaluation s 1 x α=1 ∧
        (FiniteDeformation.stack (TriangularLeftChart.pickRows (B:=A) (L:=G)*V)
          (TriangularLeftChart.pickRows (B:=A) (L:=G)*V*diagonal x)).rank=2*Fintype.card (Output s) ∧
        TriangularLeftChart.Fixed H ∧ TriangularLeftChart.readMix x k α V H=L

set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
theorem spans_of_mixed
    (L:I→Matrix G (Input (binaryLength (A:=A) (G:=G))) ℂ) (lam:I→ℂ)
    (hleft:∀ y : Nodes (binaryLength (A:=B) (G:=D)) → ℂ,Function.Injective y →
      (∀ t,y t≠0) → (∀ i t,y t≠lam i) → RealizeLeft J L lam y)
    (hdim:∃ p:Param (binaryLength (A:=B) (G:=D))→ℂ,MvPolynomial.eval p (jointRegular (binaryLength (A:=B) (G:=D)) lam)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) L lam p))≤ Fintype.card (Nodes (binaryLength (A:=B) (G:=D))))
    :
    ∃ (e:Nodes (binaryLength (A:=B) (G:=D)) ⊕ J ≃ Index (binaryLength (A:=A) (G:=G)) 1),
    ∀ own:Index (binaryLength (A:=A) (G:=G)) 1→Bool,
      (∀ o:Nodes (binaryLength (A:=B) (G:=D)),own (e (.inl o))=true) →
    PartialTangent.Spans (I:=Fin 3) (J:=Output (binaryLength (A:=A) (G:=G)) ⊕ Input (binaryLength (A:=A) (G:=G)))
      (K:=Output (binaryLength (A:=B) (G:=D)) ⊕ Input (binaryLength (A:=B) (G:=D))) own:= by
  classical
  have hpath:∀ g h,(binaryLength (A:=A) (G:=G)) g-(binaryLength (A:=B) (G:=D)) h≤3*(binaryLength (A:=B) (G:=D)) h+1:= by
    intro g h
    cases g <;> cases h <;> simp [binaryLength]

  obtain ⟨p,hp,_,ell,hell⟩:= joint_tests (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) L lam 1 one_ne_zero hpath hdim
  obtain ⟨hreg,hpole⟩ := (joint_iff (binaryLength (A:=B) (G:=D)) lam p).mp hp
  obtain ⟨hn₀,hi₀,_⟩ := (regular_iff (binaryLength (A:=B) (G:=D)) p).mp hreg
  obtain ⟨e,x,k,hx,hn,hxy₀,hl,Q,hQ,hopen⟩ := hleft _ hi₀ hn₀
    (fun i => ((regularPole_iff (binaryLength (A:=B) (G:=D)) p (lam i)).mp (hpole i)).2)
  refine ⟨e,?_⟩
  intro own hown
  let d:Nodes (binaryLength (A:=B) (G:=D))→Index (binaryLength (A:=A) (G:=G)) 1:= fun o => e (.inl o)
  have hxy:x ∘ d=node (binaryLength (A:=B) (G:=D)) p:= funext hxy₀
  let z := x ∘ e
  have hze : ∀ o,z (.inl o)=node (binaryLength (A:=B) (G:=D)) p o := hxy₀
  let K:= LinearMap.ker (jointRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) L lam p)
  let C:Nodes (binaryLength (A:=B) (G:=D))→K →ₗ[ℂ] (A ⊕ G→ℂ) :=
    fun i => (canonicalColumns (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) p i).comp K.subtype
  have hC:∀ X:K,(∀ i,ell i (C i X)=0)→X=0:= by
    intro X hX
    apply Subtype.ext
    exact hell X.val (LinearMap.mem_ker.mp X.property) hX
  let:Module.Free ℂ K:= Module.Free.of_divisionRing ℂ K
  obtain ⟨a,ha,hsep⟩:= exists_indexed_weights_with_open (E:=↥K) (G:=A ⊕ G) e
    (Module.finBasis ℂ K) C ell hC Q hQ

  obtain ⟨alpha,V,H,haα,hV',hr₀,hH,hrows⟩ := hopen _ ha
  let a' : Alpha (Nodes (binaryLength (A:=B) (G:=D))) J (A ⊕ G) → ℂ :=
    fun q => alpha (e q.1) q.2
  have heq (o : Nodes (binaryLength (A:=B) (G:=D))) (g : A ⊕ G) :
      a' (.inl o,g)=a (.inl o,g) := by
    simpa only [Equiv.symm_apply_apply] using haα o g
  let T := testLin (canonicalColumns (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) p) a'
  have hi : ∀ X,jointRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) (TriangularLeftChart.readMix x k alpha V H) lam p X=0 →
      T X=0 → X=0 := by
    rw [hrows]
    intro X hX ht
    let Y:K:= ⟨X,LinearMap.mem_ker.mpr hX⟩
    have hy:Y=0 := by
      apply hsep Y
      intro i
      have hi' : testLin C a' Y i = 0 := congrFun ht i
      simpa only [testLin,LinearMap.coe_mk,AddHom.coe_mk,heq] using hi'
    exact congrArg Subtype.val hy
  obtain ⟨F,⟨h0,h1,hm,h2⟩,hr,hjoint⟩ := TriangularLeftChart.mix_chord x lam k alpha V p T hr₀ H hH hi
  let M:= TriangularLeftChart.readMix x k alpha V F
  let P:= fun i => (F*V)*diagonal (k i)*columns (binaryLength (A:=A) (G:=G)) 1 x alpha
  have hP (i:I) (g:G) (k:Input (binaryLength (A:=A) (G:=G))) :
      P i (lowOutput (A:=A) g) k=M i g k:= rfl
  let C0:Matrix (Output (binaryLength (A:=A) (G:=G))) (Input (binaryLength (A:=B) (G:=D))) ℂ →ₗ[ℂ] (G × Input (binaryLength (A:=B) (G:=D))→ℂ):= {
    toFun:= fun Y q => Y (lowOutput (A:=A) q.1) q.2
    map_add':= by intros; rfl
    map_smul':= by intros; rfl }
  have hCA (X:Matrix (Input (binaryLength (A:=A) (G:=G))) (Output (binaryLength (A:=B) (G:=D))) ℂ):C0 (paired (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) X)=0:= by
    funext q
    rcases q with ⟨g,⟨k,j⟩⟩
    rcases k with k|k
    · have hj:j=(0:Fin 1):= Subsingleton.elim (α:=Fin 1) _ _
      subst j
      exact floor_zero_cokernel_entry X g k
    · exact Fin.elim0 j
  have hregular:= ((joint_iff (binaryLength (A:=B) (G:=D)) lam p).mp hp).1
  let W:= canonicalInverse (binaryLength (A:=B) (G:=D)) p
  let beta:= weight (binaryLength (A:=B) (G:=D)) p
  have hW:W*evaluation (binaryLength (A:=B) (G:=D)) 0 (x ∘ d) beta=1:= by
    rw [hxy]
    exact canonical_left_inverse (binaryLength (A:=B) (G:=D)) p hregular
  apply PoleRepairLift.spans_of_mixed_poles (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) own d hown x hx hn
    alpha beta V W hV' hW F h0 h1 hm h2 hr lam k hl C0 hCA _
    (fun a b he => Sum.inl.inj (e.injective he))
  intro X hX hRepair hdiag
  let Y:Residual (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)):= ⟨X,LinearMap.mem_ker.mpr hX⟩
  have hR:jointRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) M lam p Y=0:= by
    rw [← hRepair]
    change jointRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) M lam p Y =
      C0 (∑ i,P i*X*(projection (binaryLength (A:=B) (G:=D)) 0 W*diagonal (fun o => ((x ∘ d) o-lam i)⁻¹)*
        columns (binaryLength (A:=B) (G:=D)) 0 (x ∘ d) beta))
    rw [hxy,map_sum,jointRepair,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    funext q
    change (M i*X*actualPoleMoment (binaryLength (A:=B) (G:=D)) p (lam i)) q.1 q.2 =
      (P i*X*actualPoleMoment (binaryLength (A:=B) (G:=D)) p (lam i)) (lowOutput (A:=A) q.1) q.2
    rw [Matrix.mul_assoc (P i) X, Matrix.mul_assoc (M i) X]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun v:ℂ => v * (X*actualPoleMoment (binaryLength (A:=B) (G:=D)) p (lam i)) k q.2) (hP i q.1 k).symm

  have ht:T Y=0:= by
    funext o
    change testLin (canonicalColumns (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) p) a' Y o=0
    rw [← JointEvaluationChart.shared_diagonal (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) p z hze
      ((regular_iff (binaryLength (A:=B) (G:=D)) p).mp hregular).1 a' Y o]
    rw [← ResidualFactorization.diagonal_reindex (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) e z a' W X o]
    have hz : z ∘ e.symm = x := by funext n; simp [z]
    have ha' : LeftRankOpen.leftAlpha (binaryLength (A:=A) (G:=G)) e a' = alpha := by
      funext n g
      simp [LeftRankOpen.leftAlpha,a']
    rw [hz,ha']
    exact hdiag o
  exact congrArg Subtype.val (hjoint Y hR ht)
#print axioms spans_of_mixed
end ResearchVerification.Friedland.RectH2.AlignedSingleProduct
end

