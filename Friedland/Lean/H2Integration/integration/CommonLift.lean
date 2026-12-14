import ProjectedOwners

/-! Common-quotient repair on the actual residual coordinates.
The rank inequality lives on A by D entries, with output G by B.
The projection acts before the open diagonal tests. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector LocalPathWitness
  PolynomialRightChart ActualSupportRank ActualGenericCompletion ProjectedOwners
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 7800


def flattenMap (d a g B D : ℕ) :
    (Output (OrderedPathWitness.balanced d a g) × Input (OrderedPathWitness.balanced d B D) → ℂ) →ₗ[ℂ]
    Matrix (Output (OrderedPathWitness.balanced d a g)) (Input (OrderedPathWitness.balanced d B D)) ℂ where
  toFun f i j := f (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def screen (d a g B D : ℕ) :=
  (detect d a g B D).comp (flattenMap d a g B D)

def Repair (d a g B D p : ℕ) : Prop :=
  let s:=OrderedPathWitness.balanced d a g
  let t:=OrderedPathWitness.balanced d B D
  ∃ (w : ℕ) (L : Fin w → Matrix (Output s) (Input s) ℂ) (lam : Fin w → ℂ),
    (∀ u,MvPolynomial.eval u (jointRegular t lam)≠0 →
      Realize s t L lam (screen d a g B D) (detect d a g B D) (Fin (p-p)) u) ∧
    ∃ u,MvPolynomial.eval u (jointRegular t lam)≠0 ∧
      a*D ≤ Module.finrank ℂ (LinearMap.range
        ((screened s t L lam (screen d a g B D) u).comp (coords d a g B D).toLinearMap)) + p

theorem balanced_lift (d a g B D b T p : ℕ)
    (hq:p=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (H:Repair d a g B D p) : BoundedWitness b T p := by
  classical
  apply bounded_of_complex
  apply full_owner_witness
  let s:= balanced d a g
  let t:= balanced d B D
  have hq':Fintype.card (Index s 1)=p:= by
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
    (leftOwner (R:=Nodes t) (S:=Fin (p-p))) ∘ e.symm
  have hs:= h own (by intro i; simp [own,leftOwner])
  let ep:Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p) = Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp'])
  let eR:Fin p ⊕ Fin (p-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (p-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (p-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr:= reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ:Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb'])
  let eK:Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT'])
  exact reindex_axes eJ eK _ hr
#print axioms balanced_lift
end
end ResearchVerification.Friedland.RectH2.CommonFloor
