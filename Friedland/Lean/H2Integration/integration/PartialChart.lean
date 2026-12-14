import CommonLift

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector LocalPathWitness
  PolynomialRightChart ActualSupportRank ActualGenericCompletion ProjectedOwners
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 7800


def Chart (d a g B D q p : ℕ) : Prop :=
  let s:=OrderedPathWitness.balanced d a g
  let t:=OrderedPathWitness.balanced d B D
  ∃ (w : ℕ) (L : Fin w → Matrix (Output s) (Input s) ℂ) (lam : Fin w → ℂ),
    (∀ u,MvPolynomial.eval u (jointRegular t lam)≠0 →
      Realize s t L lam (screen d a g B D) (detect d a g B D) (Fin (q-p)) u) ∧
    ∃ u,MvPolynomial.eval u (jointRegular t lam)≠0 ∧
      a*D ≤ Module.finrank ℂ (LinearMap.range
        ((screened s t L lam (screen d a g B D) u).comp (coords d a g B D).toLinearMap)) + p

theorem partial_lift (d a g B D b T q p : ℕ)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (H:Chart d a g B D q p) : Witness b T q p := by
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
  obtain ⟨e,h⟩ := owner_lift s t L lam (screen d a g B D) (detect d a g B D)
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
theorem partial_one_zero (a g B D b c r p:ℕ) (hpq:p ≤ r) (hf:D ≤ B)
    (hq:r=3*(2*a+g)+2*(a+g))
    (hb:b=2*(2*a+g)+(a+g))
    (hp:p=3*B+(B+D))
    (hc:c=2*B+(B+D))
    (hsl:0 ≤ slack b c r p):Witness b c r p:= by
  let s:= balanced 1 a g
  let v:= balanced 0 B D
  have hq':Fintype.card (Index s 1)=r:= by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hp':Fintype.card (Index v 0)=p:= by
    simp only [v,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hc':Fintype.card (Output v ⊕ Input v)=c:= by
    rw [factor_card]
    simp only [v,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have horder (i j):v j ≤ s i :=
    (balanced_bounds 0 B D j).2.trans (balanced_bounds 1 a g i).1
  apply LocalPathWitness.witness_of_paths_of_detector s v b c r p hpq hq' hp' hb' hc'
  · exact regular s (fun i => (balanced_bounds 1 a g i).2)
      (Fin.castLE hf) (fun _ _ he => Fin.ext (congrArg (fun i:Fin B => i.val) he))
  · have he:= reverse_budget s v b c r p hq' hp' hb' hc' horder
    omega
theorem partial_dense (b T q p:ℕ) (hpq:p≤q) (h₁:3*b≤2*q) (h₂:q≤2*b)
    (h₃:3*T≤2*p) : Witness b T q p:= by
  let ul:= 2*b-q
  let vl:= 2*q-3*b
  let ur:= 2*T-p
  let vr:= T-2*ur
  let wr:= p-2*T
  have hb:2*ul+vl=b:= by dsimp [ul,vl]; omega
  have hq:3*ul+2*vl=q:= by dsimp [ul,vl]; omega
  have hT:2*ur+vr=T:= by dsimp [ur,vr]; omega
  have hp:3*ur+2*vr+wr=p:= by dsimp [ur,vr,wr]; omega
  apply witness_of_supports (smallLengths ul vl 0) (smallLengths ur vr wr)
    b T q p hpq
  · rw [small_output_card,add_zero]
    exact hq
  · rw [small_output_card]
    exact hp
  · rw [small_input_card]
    exact hb
  · rw [small_input_card]
    exact hT
  · exact small_le_two ul vl 0
  · exact small_le_two ur vr wr
#print axioms partial_lift
#print axioms partial_one_zero
#print axioms partial_dense
end
end ResearchVerification.Friedland.RectH2.CommonFloor
