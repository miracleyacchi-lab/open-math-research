import X2ActualMassLabelsKernel1949
import X2SelectOutgoingKernelGNext2033
import X2ShortOnOriginalOwner0857
import X2SameYOwnerIntersection0245
import X2NativeKernelFrame0203
namespace RectangularH3.X2
open TensorProduct LinearMap Module Submodule
open scoped BigOperators
variable {k B Q T C U I J H : Type*}
  [Field k] [Infinite k] [Fintype B] [Fintype Q] [Fintype T] [Fintype U]
  [Fintype I] [Fintype J] [DecidableEq B] [DecidableEq Q] [DecidableEq T] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "F" => (B ⊕ (Q ⊕ T))

theorem actual_short_primary_77_2113 (d r m dNext dOut : ℕ) (hr : r≤d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card F) (hSmall : d-r≤m)
    (sl : F→k) (s₀ s₁ : k) (hs : Function.Injective sl)
    (h₀ : ∀ l : B,sl (.inl l)≠s₀) (ha : s₀≠s₁)
    (routine : Q→J→k) (basicSecondary : C→J→k)
    (Ui : Submodule k H) (P : H→ₗ[k](I→k))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank k Ui=finrank k (F→k))
    (hK : 1+d≤finrank k (I→k))
    (hShort : Fintype.card B+Fintype.card T+Fintype.card U≤Fintype.card J)
    (hW : d≤dNext) (hN : m≤dOut)
    (hNext : finrank k Ui+(dNext-d)≤finrank k H)
    (hOut : finrank k Ui+(dOut-m)≤finrank k H)
    (need : Prop) (hPos : need→d-r<m) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B)
      (Del : Submodule k (J→k)) (z' : C⊕U→J→k)
      (D : LiteralDonor0134 k B (Q⊕T) I J) (Ψ : (F→k) ≃ₗ[k] Ui)
      (Next Out : Submodule k H) (N : Submodule k (F→k)),
      let w := massStripeW1352 (k:=k) a b
      let wp := fun t : Fin (d-r) => w (.inl t)
      let lift := nativeBasicLift0203 (K:=k) (B:=B) (E:=Q⊕T)
      let W := Submodule.span k (Set.range (lift ∘ w))
      let WP := Submodule.span k (Set.range (lift ∘ wp))
      let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 sl s₀))
      let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 sl s₁))
      let S := WP.map (coordinateDiagonal (slopeDiagonal0113 sl s₁))
      let Jp := Ui.subtype.comp Ψ.toLinearMap
      (∀ t,b t∉Set.range a) ∧ finrank k W=d ∧ finrank k N=m ∧
      S≤N ∧ Disjoint N W ∧ N⊓W₀=⊥ ∧ N⊓Wstar=S ∧
      (need→∃ x∈N,P (Jp x)≠0) ∧
      finrank k Next=dNext ∧ finrank k Out=dOut ∧
      Next ⊓ Ui=W.map Jp ∧ Out ⊓ Ui=N.map Jp ∧
      (Next.mkQ.comp Jp).ker=W ∧ (Out.mkQ.comp Jp).ker=N ∧
      Del=Submodule.span k (Set.range (z'∘Sum.inr)) ∧
      LinearIndependent k (z'∘Sum.inr) ∧
      (∀ u : U,Del.mkQ (z' (.inr u))=0) ∧
      (∀ c : C,z' (.inl c)=basicSecondary c) ∧
      D.y=(P.comp Jp)∘literalCoordinate0330 ∧ D.slope=sl ∧ D.speed=sl ∧
      (∀ q : Q,D.z (.inr (.inl q))=routine q) ∧
      LinearIndependent k (TensorProduct.map (LinearMap.id : (I→k)→ₗ[k](I→k)) Del.mkQ ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D w wp) := by
  classical
  obtain ⟨a,b,hb,_,N₀,hn₀,hSN₀,hNW,hN₀,hNs⟩ :=
    actual_mass_labels_kernel1949 d r m hr hbudget hgt hCap hSmall sl s₀ s₁ hs h₀ ha
  let w := massStripeW1352 (k:=k) a b
  let e : Fin (d-r) ↪ (Fin (d-r)⊕Fin r) := ⟨Sum.inl,Sum.inl_injective⟩
  let lift := nativeBasicLift0203 (K:=k) (B:=B) (E:=Q⊕T)
  let W := Submodule.span k (Set.range (lift ∘ w))
  let WP := Submodule.span k (Set.range (lift ∘ w ∘ e))
  let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 sl s₀))
  let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 sl s₁))
  let S := WP.map (coordinateDiagonal (slopeDiagonal0113 sl s₁))
  have hw := mass_stripe_primary_independent1352 (k:=k) a b hb
  have hLift : Function.Injective lift := by
    intro x y h
    funext l
    exact congrFun h (.inl l)
  have hWdim : finrank k W = d := by
    change finrank k (Submodule.span k (Set.range (lift ∘ w))) = _
    rw [finrank_span_eq_card (hw.map' lift (LinearMap.ker_eq_bot.mpr hLift)),
      Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.sub_add_cancel hr]
  have hm (u : Fin (d-r)⊕Fin r) : ∑ l,w u l=0 := by
    simp [w,massStripeW1352,Pi.single_apply,Finset.sum_sub_distrib,
      Finset.sum_ite_eq']
  have hK' : 1+Fintype.card (Fin (d-r)⊕Fin r)≤finrank k (I→k) := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr] using hK
  obtain ⟨Del,z',D,Fi,hDel,hz,hkill,hbasic,hy,hsD,hvD,hrout,hLead⟩ :=
    short_on_original_owner0857 sl routine basicSecondary w e Ui P hP hUi hs hw hm hK' hShort
  let Y := P.comp (Ui.subtype.comp Fi.toLinearMap)
  have hyY : Function.Surjective Y := hP.comp Fi.surjective
  have hWP : WP≤W := Submodule.span_mono (by rintro _ ⟨t,rfl⟩; exact ⟨e t,rfl⟩)
  have hSd : finrank k S≤d-r := by
    refine (Submodule.finrank_map_le _ _).trans ?_
    change (Set.range (lift ∘ w ∘ e)).finrank k ≤ d-r
    simpa only [Fintype.card_fin] using finrank_range_le_card (R:=k) (lift ∘ w ∘ e)
  have hWcap : finrank k W+m≤finrank k (F→k) := by
    rw [hWdim,Module.finrank_fintype_fun_eq_card]; exact hCap
  have hW0cap : finrank k W₀+m≤finrank k (F→k) :=
    (Nat.add_le_add_right (Submodule.finrank_map_le _ _) _).trans hWcap
  have hWScap : finrank k Wstar+m≤finrank k (F→k) :=
    (Nat.add_le_add_right (Submodule.finrank_map_le _ _) _).trans hWcap
  obtain ⟨N,hNdim,hSN,hNW',hN0,hNS,hNnz⟩ : ∃ N : Submodule k (F→k),
      finrank k N=m ∧ S≤N ∧ Disjoint N W ∧ N⊓W₀=⊥ ∧ N⊓Wstar=S ∧
       (need→∃ x∈N,Y x≠0) := by
    by_cases hn : need
    · have hYS : finrank k S<finrank k (I→k) := by omega
      obtain ⟨N,hNdim,hSN,hNw,hN0,hNs,hnz⟩ :=
        select_outgoing_kernel_77_gnext2033 W W₀ Wstar S m Y hyY hYS
          (Submodule.map_mono hWP) (hNW.mono_left hSN₀)
          ((disjoint_iff.mpr hN₀).mono_left hSN₀) hWcap hW0cap hWScap
          (hSd.trans_lt (hPos hn))
      exact ⟨N,hNdim,hSN,hNw,hN0,hNs,fun _=>hnz⟩
    · exact ⟨N₀,hn₀,hSN₀,hNW,hN₀,hNs,fun h=>False.elim (hn h)⟩
  obtain ⟨Ψ,Next,Out,hΨ,hNd,hOd,hNi,hOi,hNk,hOk⟩ :=
    same_actual_Y_and_owner_intersections_0245 Ui P Y W N dNext dOut hyY hP hUi
      (by simpa only [hWdim] using hW) (by simpa only [hNdim] using hN)
      (by simpa only [hWdim] using hNext) (by simpa only [hNdim] using hOut)
  have hy' : D.y = (P.comp (Ui.subtype.comp Ψ.toLinearMap)) ∘ literalCoordinate0330 :=
    hy.trans (congrArg (fun Z : (F→k)→ₗ[k](I→k) => Z ∘ literalCoordinate0330) hΨ.symm)
  have hnz' : need → ∃ x∈N,P ((Ui.subtype.comp Ψ.toLinearMap) x)≠0 := by
    intro hh
    obtain ⟨x,hx,hnx⟩ := hNnz hh
    refine ⟨x,hx,?_⟩
    change (P.comp (Ui.subtype.comp Ψ.toLinearMap)) x ≠ 0
    rw [hΨ]
    exact hnx
  exact ⟨a,b,Del,z',D,Ψ,Next,Out,N,hb,hWdim,hNdim,hSN,hNW',hN0,hNS,hnz',
    hNd,hOd,hNi,hOi,hNk,hOk,hDel,hz,hkill,hbasic,hy',hsD,hvD,hrout,hLead⟩

#print axioms actual_short_primary_77_2113
end RectangularH3.X2
