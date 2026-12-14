import JointChord
import AvoidPoles
section
namespace ResearchVerification.Friedland.RectH2.AlignedSingleProduct
open Matrix Module LocalParameters ActualPathBlocks
open WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart RegularRightChart SharedWeightOpen
open scoped BigOperators
variable {A G B D J I:Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype J] [Fintype I]
set_option maxHeartbeats 4500000 in
theorem spans_of_slots
    (L:I→Matrix G (Input (binaryLength (A:=A) (G:=G))) ℂ) (lam:I→ℂ)
    (hli:Function.Injective lam) (hln:∀ i,lam i≠0)
    (hleft:∀ x : TriangularLeftChart.Nodes A G → ℂ,Function.Injective x →
      (∀ t,x t≠0) → (∀ i t,x t≠lam i) → TriangularLeftChart.VariableChart x lam)
    (hdim:∃ p:Param (binaryLength (A:=B) (G:=D))→ℂ,MvPolynomial.eval p (jointRegular (binaryLength (A:=B) (G:=D)) lam)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) L lam p))≤ Fintype.card (Nodes (binaryLength (A:=B) (G:=D))))
    (e:Nodes (binaryLength (A:=B) (G:=D)) ⊕ J ≃ Index (binaryLength (A:=A) (G:=G)) 1)
    (own:Index (binaryLength (A:=A) (G:=G)) 1→Bool) (hown:∀ o:Nodes (binaryLength (A:=B) (G:=D)),own (e (.inl o))=true) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output (binaryLength (A:=A) (G:=G)) ⊕ Input (binaryLength (A:=A) (G:=G)))
      (K:=Output (binaryLength (A:=B) (G:=D)) ⊕ Input (binaryLength (A:=B) (G:=D))) own:= by
  classical
  have hpath:∀ g h,(binaryLength (A:=A) (G:=G)) g-(binaryLength (A:=B) (G:=D)) h≤3*(binaryLength (A:=B) (G:=D)) h+1:= by
    intro g h
    cases g <;> cases h <;> simp [binaryLength]

  obtain ⟨p,hp,_,ell,hell⟩:= joint_tests (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) L lam 1 one_ne_zero hpath hdim
  obtain ⟨hreg,hpole⟩ := (joint_iff (binaryLength (A:=B) (G:=D)) lam p).mp hp
  obtain ⟨hn₀,hi₀,_⟩ := (regular_iff (binaryLength (A:=B) (G:=D)) p).mp hreg
  obtain ⟨z,hzi,hzn,hzl,hze⟩ := JointEvaluationChart.avoid (J:=J)
    (node (binaryLength (A:=B) (G:=D)) p) lam hi₀ hn₀ hli hln
    (fun i => ((regularPole_iff (binaryLength (A:=B) (G:=D)) p (lam i)).mp (hpole i)).2)
  let x:Index (binaryLength (A:=A) (G:=G)) 1→ℂ:= z ∘ e.symm
  let d:Nodes (binaryLength (A:=B) (G:=D))→Index (binaryLength (A:=A) (G:=G)) 1:= fun o => e (.inl o)
  have hx:Function.Injective x:= hzi.comp e.symm.injective
  have hn:∀ n,x n≠0:= fun n => hzn (e.symm n)
  have hl:∀ i n,x n≠lam i:= fun i n => hzl i (e.symm n)
  have hxy:x ∘ d=node (binaryLength (A:=B) (G:=D)) p:= by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply] using hze o
  obtain ⟨Q,hQ,hopen⟩:= hleft x hx hn hl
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

  obtain ⟨V,hV,hr₀,hfit⟩ := hopen _ ha
  rw [TriangularLeftChart.eval_evalPoly] at hV hfit
  let alpha:= LeftRankOpen.leftAlpha (binaryLength (A:=A) (G:=G)) e a
  have hV':V*evaluation (binaryLength (A:=A) (G:=G)) 1 x alpha=1:= hV
  obtain ⟨H,hH,hrows⟩ := TriangularLeftChart.extract_fit x lam alpha V hfit L
  let T := testLin (canonicalColumns (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) p) a
  have hi : ∀ X,jointRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) (TriangularLeftChart.extractRows x lam alpha V H) lam p X=0 →
      T X=0 → X=0 := by
    rw [hrows]
    intro X hX ht
    let Y:K:= ⟨X,LinearMap.mem_ker.mpr hX⟩
    have hy:Y=0 := hsep Y (fun i => congrFun ht i)
    exact congrArg Subtype.val hy
  obtain ⟨F,⟨h0,h1,hm,h2⟩,hr,hjoint⟩ := TriangularLeftChart.joint_chord x lam alpha V p T hr₀ H hH hi
  let M:= TriangularLeftChart.extractRows x lam alpha V F
  let P:= fun i => (F*V)*diagonal (fun n => (x n-lam i)⁻¹)*columns (binaryLength (A:=A) (G:=G)) 1 x alpha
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
  apply PoleRepairLift.spans_of_free_poles (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) own d hown x hx hn
    alpha beta V W hV' hW F h0 h1 hm h2 hr lam hl C0 hCA _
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
    change testLin (canonicalColumns (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) p) a Y o=0
    rw [← JointEvaluationChart.shared_diagonal (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) p z hze
      ((regular_iff (binaryLength (A:=B) (G:=D)) p).mp hregular).1 a Y o]
    rw [← ResidualFactorization.diagonal_reindex (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) e z a W X o]
    exact hdiag o
  exact congrArg Subtype.val (hjoint Y hR ht)
end ResearchVerification.Friedland.RectH2.AlignedSingleProduct
end
