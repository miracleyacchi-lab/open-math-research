import X2ActualMassLabelsKernel1949
import X2MarkedDiagonal1352

namespace RectangularH3.X2
open Submodule LinearMap Module
variable {k B E : Type*} [Field k] [Infinite k] [Fintype B] [Fintype E]
  [DecidableEq B] [DecidableEq E]

/-- The same anchored stripes used in the physical rank construction
supply the precise supported transverse banks needed by GuardOneRaw.
The actual (77) kernel N is retained, not replaced by an unrelated seed. -/
theorem x2_native_mass_guard_banks2113 (d r m : ℕ)
    (hr : r≤d) (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card (B⊕E)) (hSmall : d-r≤m)
    (s : B⊕E→k) (star : E) (hs : Function.Injective s) (hzero : ∀ l,s l≠0) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B),
      (∀ t,b t∉Set.range a) ∧
      Function.Injective (b ∘ Sum.inl : Fin (d-r)→B) ∧
      let w := fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))
      let W := Submodule.span k (Set.range w)
      let WP := Submodule.span k (Set.range (fun t : Fin (d-r) => w (.inl t)))
      let S := WP.map (markedPhysicalDiagonal1352 s (s (.inr star)))
      let W₀ := W.map (markedPhysicalDiagonal1352 s 0)
      let Wstar := W.map (markedPhysicalDiagonal1352 s (s (.inr star)))
      (∀ x ∈ W,∀ j : E,x (.inr j)=0) ∧ WP ≤ W ∧
      finrank k W=d ∧ finrank k WP=d-r ∧ Disjoint S W ∧
      ∃ N : Submodule k (B⊕E→k), finrank k N=m ∧ S≤N ∧ Disjoint N W ∧
        N⊓W₀=⊥ ∧ N⊓Wstar=S := by
  classical
  obtain ⟨a,b,hb,hpair,hN⟩ := actual_mass_labels_kernel1949 d r m hr hbudget hgt hCap hSmall
    s 0 (s (.inr star)) hs (fun l => hzero (.inl l)) (Ne.symm (hzero (.inr star)))
  let w := fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))
  let W := Submodule.span k (Set.range w)
  let WP := Submodule.span k (Set.range (fun t : Fin (d-r) => w (.inl t)))
  have hW : ∀ x ∈ W,∀ j : E,x (.inr j)=0 := by
    intro x hx j
    have hle : W ≤ LinearMap.ker (LinearMap.proj (.inr j : B⊕E) : (B⊕E→k) →ₗ[k] k) :=
      Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; rfl)
    exact hle hx
  have hWP : WP≤W := Submodule.span_mono (by rintro _ ⟨t,rfl⟩;exact ⟨Sum.inl t,rfl⟩)
  let a' := a.trans (⟨Sum.inl,Sum.inl_injective⟩ : B↪B⊕E)
  let b' : (Fin (d-r)⊕Fin r)→B⊕E := Sum.inl ∘ b
  have hb' : ∀ t,b' t∉Set.range a' := by
    rintro t ⟨l,h⟩
    exact hb t ⟨l,Sum.inl.inj h⟩
  have hw : massStripeW1352 (k:=k) a' b' = w := by
    funext t l
    cases l <;> simp [massStripeW1352,a',b',w,Pi.single_apply]
  have hli : LinearIndependent k w := hw ▸ mass_stripe_primary_independent1352 a' b' hb'
  have hWdim : finrank k W=d := by
    change finrank k (Submodule.span k (Set.range w)) = d
    rw [finrank_span_eq_card hli]
    simp [Nat.sub_add_cancel hr]
  have hWPdim : finrank k WP=d-r := by
    change finrank k (Submodule.span k (Set.range (w ∘ (Sum.inl : Fin (d-r) → Fin (d-r)⊕Fin r)))) = d-r
    rw [finrank_span_eq_card (hli.comp Sum.inl Sum.inl_injective)]
    simp
  have hstar : ∀ l : B,s (.inl l)≠s (.inr star) := fun _ h=> Sum.inl_ne_inr (hs h)
  have hread0 := marked_physical_diagonal_map1352 s 0 (fun l => hzero (.inl l)) W hW
  have hread1 := marked_physical_diagonal_map1352 s (s (.inr star)) hstar W hW
  have hreadp := marked_physical_diagonal_map1352 s (s (.inr star)) hstar WP
    (fun x hx => hW x (hWP hx))
  obtain ⟨N,hDim,hS,hNW,h0,hInt⟩ := hN
  refine ⟨a,b,hb,hpair,hW,hWP,hWdim,hWPdim,?_,N,hDim,?_,hNW,?_,?_⟩
  · rw [hreadp]
    exact hNW.mono_left hS
  · rw [hreadp]
    exact hS
  · rw [hread0]
    exact h0
  · rw [hread1,hreadp]
    exact hInt

#print axioms x2_native_mass_guard_banks2113
end RectangularH3.X2
