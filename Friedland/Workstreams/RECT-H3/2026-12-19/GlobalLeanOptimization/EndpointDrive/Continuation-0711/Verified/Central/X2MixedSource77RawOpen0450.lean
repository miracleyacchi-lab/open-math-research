import X2MixedSource77RankIff0450
import X2PointedSource77Explicit0450
import X2NoneSource77Rank0450
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact Module
variable {G J₀ Ω : Type} [Fintype G]
variable {B Q T W WP OC EC WC : G→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
 [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
 [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
variable {b : ℕ} {m : G→ℕ}
local notation "F" => Site0203 B Q T
local notation "VB[" u "," v "]" => ((Fin b↪(Fin (m u)⊕Fin (m v)))×(Fin (m u)⊕Fin (m v)))
local notation "Slots[" n "," o "]" => (fun u=>CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
  (W u) (WP u) (OC u) (EC u) (WC u) VB[u,n u] VB[u,o u] (Fin (m u)))
local notation "Raw[" n "," o "]" => (Ω⊕(Σu,Slots[n,o] u))
private theorem eval_option_X_0711 {S Z : Type*} (q : Option S)
    (x : Z→ℂ) (a : Z) (f : S→Z) :
    eval x (q.elim (X a) (fun z=>X (f z))) = q.elim (x a) (fun z=>x (f z)) := by
  cases q <;> exact eval_X _

/-- The full literal (77) source rank factors are nonzero on the SAME
raw cofactor parameter space. Every pointed owner has the explicit paired
wave slopes 1,2,3 and a single true Out completion; starless owners
retain the original none-anchor branch. No physical target bank needs to
be replaced. -/
theorem x2_mixed_source_77_raw_open0450 (next out : G→G)
    (star : ∀u,Option (Q u⊕T u))
    (hNone : ∀u,star u=none→IsEmpty (WP u))
    (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (hDcap : ∀u,Fintype.card (WP u)≤Fintype.card (W u))
    (hBcap : ∀u,Fintype.card (W u)+Fintype.card (WP u)≤Fintype.card (B u)) :
    Generic (fun t : Raw[next,out]→ℂ =>
      ∀u, let v := fun l : Slots[next,out] u=>t (.inr ⟨u,l⟩)
        let c := (star u).elim (v .anchor) (fun q=>v (.slope (.inr q)))
        Fintype.card (W u)+Fintype.card (WP u⊕OC u)≤
          (x2MixedSource77Aug0450 v (star u) (e u) (v .anchor)).rank ∧
        Fintype.card (W u)+Fintype.card (OC u)≤
          (x2MixedSource77Aug0450 v (star u) (e u) c).rank) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  apply generic_forall
  intro u
  let p : Slots[next,out] u→MvPolynomial (Raw[next,out]) ℂ := fun l=>X (.inr ⟨u,l⟩)
  let pc := (star u).elim (p .anchor) (fun q=>p (.slope (.inr q)))
  let M0 := x2MixedSource77AugPoly0450 p (star u) (e u) (p .anchor)
  let Ms := x2MixedSource77AugPoly0450 p (star u) (e u) pc
  obtain ⟨v,h0,hs⟩ : ∃ v : Slots[next,out] u→ℂ,
      let c := (star u).elim (v .anchor) (fun q=>v (.slope (.inr q)))
      Fintype.card (W u)+Fintype.card (WP u⊕OC u)≤
        (x2MixedSource77Aug0450 v (star u) (e u) (v .anchor)).rank ∧
      Fintype.card (W u)+Fintype.card (OC u)≤
        (x2MixedSource77Aug0450 v (star u) (e u) c).rank := by
    cases he : star u with
    | none =>
      let _ : IsEmpty (WP u) := hNone u he
      exact x2_none_source_77_rank0450 (e u) (by have :=hBcap u;omega)
    | some q =>
      obtain ⟨f : WP u↪W u⟩ := Function.Embedding.nonempty_of_card_le (hDcap u)
      have hb : Fintype.card (W u⊕WP u)≤Fintype.card (B u) := by rw [Fintype.card_sum];exact hBcap u
      obtain ⟨basis⟩ := Function.Embedding.nonempty_of_card_le hb
      obtain ⟨v,hAnchor,hS,hZero,hStar,_,_,hO0,hOs⟩ := x2_pointed_source_77_explicit0450 f basis q (e u)
      refine ⟨v,?_⟩
      have hZ : ∀ b,v (.slope (.inl b))≠v .anchor := by rw [hAnchor];exact hZero
      have hR := (x2_mixed_source_77_rank_iff0450 v (some q) (e u) hS hZ hStar).mpr
      apply hR
      rw [hAnchor]
      exact ⟨hO0,hOs⟩
  have hv (t : Raw[next,out]→ℂ) :
      eval t ∘ p = fun l : Slots[next,out] u=>t (.inr ⟨u,l⟩) := by funext l; exact eval_X _
  have hc (t : Raw[next,out]→ℂ) :
      eval t pc=(star u).elim (t (.inr ⟨u,.anchor⟩)) (fun q=>t (.inr ⟨u,.slope (.inr q)⟩)) := by
    exact eval_option_X_0711 (star u) t (.inr ⟨u,.anchor⟩) (fun q=>.inr ⟨u,.slope (.inr q)⟩)
  have hM0 (t : Raw[next,out]→ℂ) : M0.map (eval t)=
      x2MixedSource77Aug0450 (fun l=>t (.inr ⟨u,l⟩)) (star u) (e u) (t (.inr ⟨u,.anchor⟩)) := by
    rw [show M0=x2MixedSource77AugPoly0450 p (star u) (e u) (p .anchor) from rfl,
        x2_mixed_source_77_aug_poly_read0450,hv,eval_X]
  have hMs (t : Raw[next,out]→ℂ) : Ms.map (eval t)=
      x2MixedSource77Aug0450 (fun l=>t (.inr ⟨u,l⟩)) (star u) (e u)
        ((star u).elim (t (.inr ⟨u,.anchor⟩)) (fun q=>t (.inr ⟨u,.slope (.inr q)⟩))) := by
    rw [show Ms=x2MixedSource77AugPoly0450 p (star u) (e u) pc from rfl,
        x2_mixed_source_77_aug_poly_read0450,hv,hc]
  let t₀ : Raw[next,out]→ℂ := Sum.elim 0 (fun l=>if he:l.1=u then v (he ▸ l.2) else 0)
  have ht : (fun l : Slots[next,out] u=>t₀ (.inr ⟨u,l⟩))=v := by funext l;simp [t₀]
  have h0' : Fintype.card (W u)+Fintype.card (WP u⊕OC u)≤(M0.map (eval t₀)).rank := by
    rw [hM0,ht,congrFun ht .anchor]; exact h0
  have hs' : Fintype.card (W u)+Fintype.card (OC u)≤(Ms.map (eval t₀)).rank := by
    rw [hMs]; have he := ht
    change (fun l : Slots[next,out] u=>t₀ (.inr ⟨u,l⟩))=v at he
    have hca : (star u).elim (t₀ (.inr ⟨u,.anchor⟩)) (fun q=>t₀ (.inr ⟨u,.slope (.inr q)⟩)) =
        (star u).elim (v .anchor) (fun q=>v (.slope (.inr q))) := by
      exact congrArg (fun w : Slots[next,out] u→ℂ => (star u).elim (w .anchor) (fun q=>w (.slope (.inr q)))) he
    rw [ht,hca]
    exact hs
  refine ((generic_rank_at_least_witness_0113 M0 t₀).and
    (generic_rank_at_least_witness_0113 Ms t₀)).mono ?_
  intro t h
  rw [hM0 t,hMs t] at h
  exact ⟨h0'.trans h.1,hs'.trans h.2⟩
#print axioms x2_mixed_source_77_raw_open0450
end RectangularH3.X2
