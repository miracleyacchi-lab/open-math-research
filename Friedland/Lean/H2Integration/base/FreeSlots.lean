import SlotLift
import Channels
namespace ResearchVerification.Friedland.RectH2.JointWitness
open WeightedMoments LocalParameters PartialTangent DenseSupportWitness OrderedPathWitness
  BinaryDetector DirectCapacity SelectedPole AlignedSingleProduct
  PolynomialRightChart ActualGenericCompletion ActualSupportRank Module
def SlotData (a g u d:ℕ):Prop :=
  let s:Fin a ⊕ Fin g→ℕ:= binaryLength
  let t:Fin u ⊕ Fin d→ℕ:= binaryLength
  ∃ n:ℕ, ∃ lam:Fin n→ℂ, Function.Injective lam ∧ (∀ i,lam i≠0) ∧
  ∃ L:Fin n→Matrix (Fin g) (Input s) ℂ,
    1≤n ∧ 0<g ∧ a*(n-1)≤g*2 ∧
    ∃ p:Param t→ℂ,MvPolynomial.eval p (jointRegular t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair s t L lam p))≤ Fintype.card (Nodes t)
theorem of_slot_data (a g u d b T q p:ℕ)
    (hpq:p≤q)
    (hq:q=5*a+2*g) (hb:b=3*a+g)
    (hp:p=4*u+d) (hT:T=3*u+d)
    (hdata:SlotData a g u d):Witness b T q p:= by
  classical
  let s:Fin a ⊕ Fin g→ℕ:= AlignedSingleProduct.binaryLength
  let t:Fin u ⊕ Fin d→ℕ:= AlignedSingleProduct.binaryLength
  have hs:(∑ i:Fin a ⊕ Fin g,s i)=a:= by
    simp [s,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have ht:(∑ i:Fin u ⊕ Fin d,t i)=u:= by
    simp [t,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have hq':Fintype.card (Index s 1)=q:= by
    rw [UnequalFloorWitness.index_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hp':Fintype.card (Index t 0)=p:= by
    rw [UnequalFloorWitness.index_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [UnequalFloorWitness.factor_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hT':Fintype.card (Output t ⊕ Input t)=T:= by
    rw [UnequalFloorWitness.factor_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hc:Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p))=
      Fintype.card (Index s 1):= by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp',hq']
    omega
  let e:PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own:Index s 1→Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o:PolynomialRightChart.Nodes t):own (e (.inl o))=true:= by
    simp [own,leftOwner]
  obtain ⟨n,lam,hli,hln,L,hn,hg,hslots,hdim⟩:= hdata
  have hspan:= spans_of_slots L lam hli hln
    (fun x hx hx₀ ha => TriangularLeftChart.fit_nodes hn
      (by simpa only [Fintype.card_fin] using hslots) (⟨0,hg⟩ : Fin g)
      x hx hx₀ lam hli hln ha) hdim e own hown
  let ep:Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p)=Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp'])
  let eR:Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hspan':= reindex_labels eR own hspan
  rw [hlabels] at hspan'
  let eJ:Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb'])
  let eK:Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT'])
  exact LocalPathWitness.reindex_axes eJ eK _ hspan'
end ResearchVerification.Friedland.RectH2.JointWitness
