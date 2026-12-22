import X2OriginalMarkedLedger0534
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

/-- Choose one original canonical B/Q/T ledger, one owner frame family
e and one marked label table. Every receiver uses this same family.
The third split is on the actual two predecessor owners, with its
literal remaining number of third coordinates. -/
theorem x2_original_chart_labels0534 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (y : Fin a→ℕ) :
    let M:=balancedOwner100 a R
    let d:=fun u=>M u+M (finRotate a u)-b
    let out:=G.trans (finRotate a)
    let o:=fun u=>M u+M (out u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let pc:=fun u=>M u-q u-eps u
    let B:=fun u=>Fin (pc u)
    let Q:=fun u=>Fin (q u)
    let T:=fun u=>Fin (eps u)
    let W:=fun u=>Fin (d u-r u)⊕Fin (r u)
    let WP:=fun u=>Fin (d u-r u)
    let OC:=fun u=>Fin (o u-(d u-r u))
    let EC:=fun u=>Fin (M u-(d u+o u))
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    ∃ (_e : ∀u,Site0203 B Q T u ≃ W u⊕(WP u⊕OC u)⊕EC u)
      (star : ∀u,Option (Q u⊕T u)),
      (∀u,Fintype.card (Site0203 B Q T u)=M u) ∧
      (∀u,Subsingleton (T u)) ∧
      (∀u,star u=none→eps u=0) ∧
      (∀u,0<rem u→∃ t : T u,star u=some (.inr t)) ∧
      (∀u,rem u=0→star u=none) ∧
      ∀ (g p : Fin a) (c : ℕ), finRotate a p=g → M p+M g≤c →
        Nonempty (Fin c ≃ (Site0203 B Q T g⊕Site0203 B Q T p)⊕Fin (c-b-d p)) := by
  classical
  intro M d out o q rem eps r pc B Q T W WP OC EC hD hK hOut hBasic hMass
  have hDims := x2_original_native_dims0450 ha G y hD hK hOut hBasic hMass
  obtain ⟨_,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  let e (u : Fin a) : Site0203 B Q T u ≃ W u⊕(WP u⊕OC u)⊕EC u :=
    Classical.choice (hDims.2.1 u)
  let star (u : Fin a) : Option (Q u⊕T u) :=
    if h : rem u=0 then none else some (.inr ⟨0,by change 0<(if rem u=0 then 0 else 1);simp [h]⟩)
  have hSites (u : Fin a) : Fintype.card (Site0203 B Q T u)=M u := by
    have hs := (hDims.1 u).2.2.2.2
    change pc u+q u+eps u=M u at hs
    simpa only [Site0203,B,Q,T,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using hs
  refine ⟨e,star,hSites,?_,?_,?_,?_,?_⟩
  · intro u
    have he : eps u≤1 := by change (if rem u=0 then 0 else 1)≤1; split <;> omega
    constructor
    intro x z
    apply Fin.ext
    have hx := x.isLt
    have hz := z.isLt
    change x.val<eps u at hx
    change z.val<eps u at hz
    omega
  · intro u hu
    by_cases h : rem u=0
    · change (if rem u=0 then 0 else 1)=0
      rw [if_pos h]
    · simp [star,h] at hu
  · intro u hu
    have hn : rem u≠0 := Nat.ne_of_gt hu
    let t : T u := ⟨0,by change 0<(if rem u=0 then 0 else 1);simp [hn]⟩
    exact ⟨t,by simp [star,hn,t]⟩
  · intro u hu
    simp [star,hu]
  · intro g p c hp hC
    exact x2_paper_original_third_split2159 g p hp hSites (hPair p g) hC

#print axioms x2_original_chart_labels0534
end RectangularH3.X2
