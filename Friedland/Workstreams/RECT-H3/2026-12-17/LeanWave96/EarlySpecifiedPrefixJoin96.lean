import EarlyPaidMaterialize93

namespace RectangularH3.EarlyTransport46

/-- Join paid and residual labels while preserving the specified paid target
ordering. Surjectivity onto the paid prefix is a consequence of cardinality,
not another hypothesis. -/
theorem specified_paid_prefix_join96 {U I G : Type*} [Fintype U] [Fintype G] [DecidableEq I] [DecidableEq G]
    (src : U → I) (dst : U → G) (S : I → Nat) (Q : G → Nat)
    (U₀ : I → Nat) (V₀ Qr : G → Nat) (ok : I → G → Prop)
    (hS : ∀ i, U₀ i ≤ S i) (hQ : ∀ g, V₀ g + Qr g = Q g)
    (hs : ∀ i, Fintype.card {u : U // src u = i} = U₀ i)
    (ht : ∀ g, Fintype.card {u : U // dst u = g} = V₀ g)
    (hp : ∀ u, ok (src u) (dst u))
    (pre : U ↪ (Σ g, Fin (V₀ g)))
    (hpre : ∀ u, (pre u).1 = dst u)
    (f : (Σ g, Fin (Qr g)) ↪ (Σ i, Fin (S i)))
    (hf : ∀ x, ok (f x).1 x.1 ∧ U₀ (f x).1 ≤ (f x).2.val) :
    ∃ (paidSrc : U ↪ (Σ i, Fin (S i)))
      (route : (Σ g, Fin (Q g)) ↪ (Σ i, Fin (S i))),
      (∀ u, (paidSrc u).1 = src u ∧ (paidSrc u).2.val < U₀ (src u) ∧
        route ⟨(pre u).1,⟨(pre u).2.val,by
          have h := (pre u).2.isLt
          rw [← hQ]
          omega⟩⟩ = paidSrc u) ∧
      (∀ x, ok (route x).1 x.1) ∧
      (∀ (x : Σ g, Fin (Q g)), x.2.val < V₀ x.1 →
        ∃ u : U, (⟨(pre u).1,⟨(pre u).2.val,by
          have h := (pre u).2.isLt
          rw [← hQ]
          omega⟩⟩ : Σ g, Fin (Q g)) = x) ∧
      ∀ x : Σ g, Fin (Qr g),
        route ⟨x.1,⟨V₀ x.1 + x.2.val,by have h := x.2.isLt; rw [← hQ]; omega⟩⟩ = f x := by
  obtain ⟨s,_,hs',_,_,_⟩ := materialize_paid_units93 src dst S Q U₀ V₀ hS
    (fun g => by rw [← hQ]; omega) hs ht
  let pref : (Σ g, Fin (V₀ g)) ↪ (Σ g, Fin (Q g)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl G)
      (fun g => Fin.castLEEmb (by change V₀ g ≤ Q g; rw [← hQ g]; omega))
  let t := pre.trans pref
  have ht' (u : U) : (t u).1 = dst u ∧ (t u).2.val < V₀ (dst u) := by
    exact ⟨hpre u,(hpre u) ▸ (pre u).2.isLt⟩
  have preSurj : Function.Surjective pre :=
    ((Fintype.bijective_iff_injective_and_card pre).mpr
      ⟨pre.injective,Fintype.card_congr (paidAddress93 dst V₀ ht)⟩).2
  have htall (x : Σ g, Fin (Q g)) (hx : x.2.val < V₀ x.1) : x ∈ Set.range t := by
    let y : Σ g, Fin (V₀ g) := ⟨x.1,⟨x.2.val,hx⟩⟩
    obtain ⟨u,hu⟩ := preSurj y
    refine ⟨u,?_⟩
    change pref (pre u) = x
    rw [hu]
    rfl
  let residual : (Σ g, Fin (Qr g)) ↪ (Σ g, Fin (Q g)) := by
    refine Function.Embedding.sigmaMap (Function.Embedding.refl G) fun g => ?_
    refine ⟨fun k => ⟨V₀ g + k.val,?_⟩,?_⟩
    · have hk := k.isLt
      change V₀ g + k.val < Q g
      rw [← hQ g]
      omega
    · intro x y he
      apply Fin.ext
      have he' := congrArg Fin.val he
      change V₀ g + x.val = V₀ g + y.val at he'
      omega
  let target : U ⊕ (Σ g, Fin (Qr g)) → (Σ g, Fin (Q g)) := Sum.elim t residual
  let source : U ⊕ (Σ g, Fin (Qr g)) → (Σ i, Fin (S i)) := Sum.elim s f
  have hti : Function.Injective target := by
    intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (t.injective h)
      | inr v =>
        have hh : t u = residual v := h
        have hidx : (t u).1 = v.1 := congrArg Sigma.fst hh
        have htlt : (t u).2.val < V₀ (t u).1 := (congrArg V₀ (ht' u).1).symm ▸ (ht' u).2
        have hval := congrArg (fun x : Σ g, Fin (Q g) => x.2.val) hh
        change (t u).2.val = V₀ v.1 + v.2.val at hval
        rw [congrArg V₀ hidx] at htlt
        omega
    | inr u =>
      cases y with
      | inl v =>
        have hh : t v = residual u := h.symm
        have hidx : (t v).1 = u.1 := congrArg Sigma.fst hh
        have htlt : (t v).2.val < V₀ (t v).1 := (congrArg V₀ (ht' v).1).symm ▸ (ht' v).2
        have hval := congrArg (fun x : Σ g, Fin (Q g) => x.2.val) hh
        change (t v).2.val = V₀ u.1 + u.2.val at hval
        rw [congrArg V₀ hidx] at htlt
        omega
      | inr v => exact congrArg Sum.inr (residual.injective h)
  have hsi : Function.Injective source := by
    intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (s.injective h)
      | inr v =>
        have hh : s u = f v := h
        have hlt : (s u).2.val < U₀ (s u).1 := (congrArg U₀ (hs' u).1).symm ▸ (hs' u).2
        rw [hh] at hlt
        exact (Nat.not_lt_of_ge (hf v).2 hlt).elim
    | inr u =>
      cases y with
      | inl v =>
        have hh : s v = f u := h.symm
        have hlt : (s v).2.val < U₀ (s v).1 := (congrArg U₀ (hs' v).1).symm ▸ (hs' v).2
        rw [hh] at hlt
        exact (Nat.not_lt_of_ge (hf u).2 hlt).elim
      | inr v => exact congrArg Sum.inr (f.injective h)
  have hts : Function.Surjective target := by
    rintro ⟨g,k⟩
    by_cases hk : k.val < V₀ g
    · obtain ⟨u,hu⟩ := htall ⟨g,k⟩ hk
      exact ⟨Sum.inl u,hu⟩
    · let x : Fin (Qr g) := ⟨k.val - V₀ g,by have h := k.isLt; have hh := hQ g; omega⟩
      refine ⟨Sum.inr ⟨g,x⟩,?_⟩
      have he : (⟨V₀ g + x.val,by have h := x.isLt; rw [← hQ g]; omega⟩ : Fin (Q g)) = k := by
        apply Fin.ext
        change V₀ g + (k.val - V₀ g) = k.val
        omega
      exact congrArg (Sigma.mk g) he
  let eqv := Equiv.ofBijective target ⟨hti,hts⟩
  let route := eqv.symm.toEmbedding.trans (⟨source,hsi⟩ : _ ↪ _)
  have paid (u : U) : route (t u) = s u := by
    change source (eqv.symm (eqv (Sum.inl u))) = _
    rw [eqv.symm_apply_apply]
    rfl
  have rest (v : Σ g, Fin (Qr g)) : route (residual v) = f v := by
    change source (eqv.symm (eqv (Sum.inr v))) = _
    rw [eqv.symm_apply_apply]
    rfl
  refine ⟨s,route,fun u => ⟨(hs' u).1,(hs' u).2,paid u⟩,?_,htall,rest⟩
  intro x
  obtain ⟨z,rfl⟩ := hts x
  cases z with
  | inl u =>
    change ok (route (t u)).1 (t u).1
    rw [paid,(hs' u).1,(ht' u).1]
    exact hp u
  | inr v =>
    change ok (route (residual v)).1 v.1
    rw [rest]
    exact (hf v).1

#print axioms specified_paid_prefix_join96
end RectangularH3.EarlyTransport46
