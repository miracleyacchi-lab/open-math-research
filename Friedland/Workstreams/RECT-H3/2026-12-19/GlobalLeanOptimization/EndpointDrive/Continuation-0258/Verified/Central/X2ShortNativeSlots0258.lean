import X2PaperOriginalLabels2159
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

theorem x2_short_native_slots0258 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) {F : Fin a → Type*} [∀u,Fintype (F u)]
    (hF : ∀u,Fintype.card (F u)=balancedOwner100 a R u) (r : Fin a→ℕ) :
    let M := balancedOwner100 a R
    let d := fun u=>M u+M (finRotate a u)-b
    let out := G.trans (finRotate a)
    let o := fun u=>M u+M (out u)-b
    (∀u,2≤d u) → (∀u,d u<b-M (out u)) →
    (∀u,r u≤d u) → (∀u,d u-r u≤o u) →
    let W := fun u=>Fin (d u-r u) ⊕ Fin (r u)
    let WP := fun u=>Fin (d u-r u)
    let OC := fun u=>Fin (o u-(d u-r u))
    let EC := fun u=>Fin (M u-(d u+o u))
    ∃ _e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u,
      (∀u,Fintype.card (W u)=d u) ∧
      (∀u,Fintype.card (WP u)+Fintype.card (OC u)=o u) ∧
      (∀u,r u=d u → Fintype.card (OC u)+(b-M (out u))=Fintype.card (F u)) := by
  classical
  intro M d out o hD hDout hr hs W WP OC EC
  obtain ⟨hM,hPair,hTriple⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  have hBudget (u : Fin a) : d u+o u≤M u := by
    have hn := hPair u (finRotate a u)
    have ho := hPair u (out u)
    have ht := hTriple u
    change M u+M (finRotate a u)+M (out u)≤2*b at ht
    change (M u+M (finRotate a u)-b)+(M u+M (out u)-b)≤M u
    dsimp only [M,out] at hn ho ht ⊢
    omega
  have hW (u : Fin a) : Fintype.card (W u)=d u := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    have h := hr u
    omega
  have hO (u : Fin a) : Fintype.card (WP u)+Fintype.card (OC u)=o u := by
    simp only [WP,OC,Fintype.card_fin]
    have h := hs u
    omega
  refine ⟨fun u=>Fintype.equivOfCardEq ?_,hW,hO,?_⟩
  · simp only [Fintype.card_sum,hW,hF,EC,Fintype.card_fin]
    have hb := hBudget u
    have ho := hO u
    change M u = d u + ((Fintype.card (WP u)+Fintype.card (OC u)) + (M u-(d u+o u)))
    rw [ho]
    omega
  · intro u h
    have ho := hO u
    have hu := hM (out u)
    have hp := hPair u (out u)
    simp only [WP,Fintype.card_fin] at ho
    have hz : d u-r u=0 := by omega
    have hOC : Fintype.card (OC u)=o u := by omega
    rw [hF,hOC]
    change (M u+M (out u)-b)+(b-M (out u))=M u
    dsimp only [M,out] at hu hp ⊢
    omega
#print axioms x2_short_native_slots0258
end RectangularH3.X2
