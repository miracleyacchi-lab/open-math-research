import X2SameStripePhysicalFlags1352
import X2AnchorLabelDefs1949
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k B E : Type*} [Field k] [Infinite k] [Fintype B] [Fintype E]
  [DecidableEq B] [DecidableEq E]

theorem actual_mass_labels_kernel1949 (d r m : ℕ) (hr : r≤d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card (B⊕E)) (hSmall : d-r≤m)
    (s : B⊕E→k) (s₀ s₁ : k) (hs : Function.Injective s)
    (h₀ : ∀ l : B,s (.inl l)≠s₀) (ha : s₀≠s₁) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B),
      (∀ t,b t∉Set.range a) ∧
      (Function.Injective (b ∘ Sum.inl : Fin (d-r)→B)) ∧
      let w := fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))
      let W := Submodule.span k (Set.range w)
      let Ws := Submodule.span k (Set.range (fun t : Fin (d-r) => w (.inl t)))
      let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 s s₀))
      let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 s s₁))
      let S := Ws.map (coordinateDiagonal (slopeDiagonal0113 s s₁))
      ∃ N : Submodule k (B⊕E→k), finrank k N=m ∧ S≤N ∧ Disjoint N W ∧
        N⊓W₀=⊥ ∧ N⊓Wstar=S := by
  classical
  let p := Fintype.card B
  let A := Fin (d-r)
  let R := Fin r
  let C := Fin (p-(2*(d-r)+r))
  let L := PairLabels0134 A R C
  have hCard : Fintype.card L = Fintype.card B := by
    simp only [L,A,R,C,PairLabels0134,Fintype.card_sum,Fintype.card_fin]
    dsimp [p]
    omega
  let e : L ≃ B := Fintype.equivOfCardEq hCard
  let q : A⊕C := if h : 0<d-r then .inl ⟨0,h⟩ else .inr ⟨0, by dsimp [p]; omega⟩
  let a : (A⊕R)↪B := (anchorPos1858 (C:=C)).trans e.toEmbedding
  let b : (A⊕R)→B := e ∘ anchorNeg1858 q
  have hb : ∀ t,b t∉Set.range a := by
    rintro t ⟨u,hu⟩
    have he : anchorPos1858 u = anchorNeg1858 q t := e.injective hu
    generalize hq : q = q' at he
    rcases u with (u|u) <;> rcases t with (t|t) <;> rcases q' with (q'|q')
    all_goals first
      | exact Sum.inl_ne_inr (Sum.inl.inj he)
      | exact Sum.inl_ne_inr he
      | exact Sum.inr_ne_inl he
      | exact Sum.inl_ne_inr (Sum.inr.inj he)
  have hp : Function.Injective (b ∘ Sum.inl : A→B) := by
    intro u v he
    change e (.inl (.inr u)) = e (.inl (.inr v)) at he
    exact Sum.inr.inj (Sum.inl.inj (e.injective he))
  let A₀ := a.trans (⟨Sum.inl,Sum.inl_injective⟩ : B↪B⊕E)
  let B₀ : A ⊕ R → B ⊕ E := fun t => Sum.inl (b t)
  have hb₀ : ∀ t, B₀ t∉Set.range A₀ := by
    rintro t ⟨u,hu⟩
    exact hb t ⟨u,Sum.inl.inj hu⟩
  have hp₀ : Function.Injective (B₀ ∘ Sum.inl : A→B⊕E) := Sum.inl_injective.comp hp
  have he (t : A⊕R) : massStripeW1352 (k:=k) A₀ B₀ t =
      Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k)) := by
    funext l
    cases l <;> simp [massStripeW1352,A₀,B₀,Pi.single_apply]
  refine ⟨a,b,hb,hp,?_⟩
  have h := same_stripe_select_kernel_771352 A₀ B₀ hb₀ hp₀ s s₀ s₁
    (fun x e => hb₀ (.inl x) ⟨.inl x,hs e⟩) (fun x => h₀ (a x)) ha m
    (by simpa [A,R,Fintype.card_sum,Nat.sub_add_cancel hr] using hCap)
    (by simpa [A] using hSmall)
  have hfun : massStripeW1352 (k:=k) A₀ B₀ =
      (fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))) := funext he
  simpa only [hfun] using h

#print axioms actual_mass_labels_kernel1949
end RectangularH3.X2
