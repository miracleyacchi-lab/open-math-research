import RealizeDonors

namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart AlignedSingleProduct RegularRightChart PoleCompression
  PartialTangent DenseSupportWitness OrderedPathWitness
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 7000
variable {A G B D : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D]
variable {J : A → Type} [∀ a,Fintype (J a)]

theorem rank_to_tests (w : G → ∀ a,Fin 2 ⊕ J a → ℂ)
    (beta : B → D → ℂ) (x : B → Fin 4 → ℂ) (z : D → ℂ)
    (V : Matrix (TriangularRightChart.Nodes B D) (TriangularRightChart.Nodes B D) ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hx : Function.Injective (TriangularRightChart.nodes x z))
    (hn : ∀ n,TriangularRightChart.nodes x z n≠0) (hV : V*TriangularRightChart.chart x z beta=1)
    (ha : ∀ n i,TriangularRightChart.nodes x z n≠u i)
    (hr : Fintype.card A * Fintype.card D ≤
      (TriangularRightChart.selectedSum (TriangularRightChart.leftArrays w) beta x z V u).rank +
      Fintype.card (TriangularRightChart.Nodes B D)) :
    ∃ p : Param (paths B D) → ℂ,MvPolynomial.eval p (jointRegular (paths B D) u)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair (paths A G) (paths B D)
        (TriangularLeftChart.prescribed w) u p)) ≤ Fintype.card (PolynomialRightChart.Nodes (paths B D)) := by
  have hx' (b) : Function.Injective (x b) := by
    intro i j hij
    have hh : TriangularRightChart.highNode (L:=D) b i =
      TriangularRightChart.highNode b j := hx hij
    exact Fin.ext (congrArg (fun s : TriangularRightChart.Nodes B D => s.2.val) hh)
  obtain ⟨p,hreg,hnodes⟩ := simultaneous x z beta u hx hn ha
  refine ⟨p,hreg,?_⟩
  let L := TriangularLeftChart.prescribed w
  have he : actualMatrix (B:=B) (D:=D) L u p =
      TriangularRightChart.selectedSum (TriangularRightChart.leftArrays w) beta x z V u := by
    unfold actualMatrix
    simp only [hnodes]
    ext q v
    apply Finset.sum_congr rfl
    intro i _
    have hentry := TriangularRightChart.selected_pole_entry x z beta V hV hx'
      (fun b j => hn (TriangularRightChart.highNode b j))
      (fun l => hn (TriangularRightChart.lowNode l)) (u i)
      (fun b j => ha (TriangularRightChart.highNode b j) i)
      (fun l => ha (TriangularRightChart.lowNode l) i) q.2 v.2
    exact congrArg (fun c => TriangularRightChart.leftArrays w i q.1 v.1 * c) hentry.symm
  have hh := projected_dimension (B:=B) (D:=D) L u p
  rw [he] at hh
  rw [← nullity]
  exact Nat.le_of_add_le_add_left (hh.le.trans hr)

theorem witness_of_mixed (b T q p : ℕ) (hpq : p≤q)
    (hq : q=5*Fintype.card A+2*Fintype.card G) (hb : b=3*Fintype.card A+Fintype.card G)
    (hp : p=4*Fintype.card B+Fintype.card D) (hT : T=3*Fintype.card B+Fintype.card D)
    (idx : ∀ a,J a ↪ Fin 5)
    (slots : Fintype.card A + (∑ a,Fintype.card (J a)) ≤ Fintype.card G*2)
    (cap : (∑ a,Fintype.card (J a)) + p ≤ q)
    (g₀ : G) (w : G → ∀ a,Fin 2 ⊕ J a → ℂ) (u : Fin 2 ⊕ Sigma J → ℂ)
    (hi : Function.Injective u) (h0 : ∀ i,u i≠0)
    (hdim : ∃ v : Param (paths B D) → ℂ,MvPolynomial.eval v (jointRegular (paths B D) u)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair (paths A G) (paths B D)
        (TriangularLeftChart.prescribed w) u v)) ≤ Fintype.card (PolynomialRightChart.Nodes (paths B D))) :
    Witness b T q p := by
  classical
  let s := paths A G
  let t := paths B D
  have hs : (∑ i:A ⊕ G,s i)=Fintype.card A := by
    simp [s,paths,binaryLength,Fintype.sum_sum_type]
  have ht : (∑ i:B ⊕ D,t i)=Fintype.card B := by
    simp [t,paths,binaryLength,Fintype.sum_sum_type]
  have hq' : Fintype.card (Index s 1)=q := by
    rw [UnequalFloorWitness.index_card,hs,Fintype.card_sum]
    omega
  have hp' : Fintype.card (Index t 0)=p := by
    rw [UnequalFloorWitness.index_card,ht,Fintype.card_sum]
    omega
  have hb' : Fintype.card (Output s ⊕ Input s)=b := by
    rw [UnequalFloorWitness.factor_card,hs,Fintype.card_sum]
    omega
  have hT' : Fintype.card (Output t ⊕ Input t)=T := by
    rw [UnequalFloorWitness.factor_card,ht,Fintype.card_sum]
    omega
  have hcap : (∑ a,Fintype.card (J a)) + Fintype.card (TriangularRightChart.Nodes B D) ≤
      Fintype.card A*5 + Fintype.card G*2 := by rw [nodes_size];omega
  have hsize : Fintype.card (TriangularRightChart.Nodes B D) + Fintype.card (Fin (q-p)) =
      Fintype.card (TriangularLeftChart.Nodes A G) := by
    change Fintype.card (Index t 0)+Fintype.card (Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_fin,hp',hq']
    omega
  obtain ⟨e,hspan₀⟩ := spans_of_mixed (J:=Fin (q-p)) (B:=B) (D:=D) (TriangularLeftChart.prescribed w) u
    (TriangularLeftChart.realize idx slots hcap hsize g₀ w u hi h0) hdim
  let own : Index s 1 → Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hspan := hspan₀ own (by intro o; simp [own,leftOwner])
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
#print axioms rank_to_tests
#print axioms witness_of_mixed
end
end ResearchVerification.Friedland.RectH2.Chain
