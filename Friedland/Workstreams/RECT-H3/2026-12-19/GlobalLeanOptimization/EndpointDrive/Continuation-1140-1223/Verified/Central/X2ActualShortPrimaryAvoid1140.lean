import X2ActualMassLabelsKernel1949
import X2LiteralShortLeadingAvoid1059
import X2ShortPhysicalThird0245
import X2ShortRetained0245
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

theorem actual_short_primary_avoid_1140 (d r m dNext dOut : ℕ) (hr : r≤d)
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
    (need : Prop) (hPos : need→d-r<m) (hRankN : m≤finrank k (I→k)) :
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
      (need→∃ x∈N,P (Jp x)≠0) ∧ Disjoint N (P.comp Jp).ker ∧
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
  have hU : Fintype.card U≤Fintype.card J := by omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le hU
  let zb : U→J→k := Pi.basisFun k J ∘ pick
  have hZ : LinearIndependent k zb := (Pi.basisFun k J).linearIndependent.comp pick pick.injective
  let Del : Submodule k (J→k) := span k (Set.range zb)
  have hDel : finrank k Del=Fintype.card U := finrank_span_eq_card hZ
  have hSpan := Del.finrank_quotient_add_finrank
  rw [hDel,Module.finrank_fintype_fun_eq_card] at hSpan
  have hBudget : Fintype.card B+Fintype.card T≤finrank k ((J→k)⧸Del) := by omega
  obtain ⟨z,hR,hZq⟩ := choose_short_physical_third_0245 Del.mkQ Del.mkQ_surjective routine hBudget
  have hE : finrank k (I→k)≤finrank k (F→k) :=
    hUi ▸ LinearMap.finrank_le_finrank_of_surjective hP
  obtain ⟨D,Y,hyY,hSep,hy,hsD,hvD,hDz,hLeadFull⟩ :=
    literal_short_leading_projected_rank_avoid1059 sl primaryEval0245 z Del.mkQ w N₀ hs hw hm hZq hK'
      (by rwa [hn₀]) hE
  have hlit : LinearIndependent k (TensorProduct.map
      (LinearMap.id : (I→k)→ₗ[k](I→k)) Del.mkQ ∘
      actualReceiverEquiv0134.symm ∘ fullPrimary0245 D w) := by
    have he : fullPrimary0245 D w =
        (fun a : Sigma (fun _ : B⊕T => Option (Fin (d-r)⊕Fin r)) =>
          match a.2 with
          | none => ordinary0134 D (primaryEval0245 a.1)
          | some d => primaryDifference0134 D (primaryEval0245 a.1) (w d)) := by
      funext a
      obtain ⟨i,j⟩ := a
      cases j <;> rfl
    rw [he]
    convert hLeadFull using 1
    funext u
    obtain ⟨i,j⟩ := u
    cases j <;> rfl
  have hsub := hlit.comp (retainedPrimaryMark0245 (B:=B) (T:=T) e)
    (retainedPrimaryMark0245 (B:=B) (T:=T) e).injective
  rw [Function.comp_assoc,Function.comp_assoc,primary_column_restrict_0245] at hsub
  let N := N₀
  let z' : C⊕U→J→k := Sum.elim basicSecondary zb
  have hkill (u : U) : Del.mkQ (z' (.inr u))=0 := by
    change zb u∈LinearMap.ker Del.mkQ
    rw [Del.ker_mkQ]
    exact Submodule.subset_span ⟨u,rfl⟩
  have hrout (q : Q) : D.z (.inr (.inl q))=routine q := by
    rw [hDz]; exact hR q
  have hNdim : finrank k N=m := hn₀
  obtain ⟨Ψ,Next,Out,hΨ,hNd,hOd,hNi,hOi,hNk,hOk⟩ :=
    same_actual_Y_and_owner_intersections_0245 Ui P Y W N dNext dOut hyY hP hUi
      (by simpa only [hWdim] using hW) (by simpa only [hNdim] using hN)
      (by simpa only [hWdim] using hNext) (by simpa only [hNdim] using hOut)
  have hy' : D.y = (P.comp (Ui.subtype.comp Ψ.toLinearMap)) ∘ literalCoordinate0330 :=
    hy.trans (congrArg (fun Z : (F→k)→ₗ[k](I→k) => Z ∘ literalCoordinate0330) hΨ.symm)
  have hnz' : need → ∃ x∈N,P ((Ui.subtype.comp Ψ.toLinearMap) x)≠0 := by
    intro hh
    have hPosN : 0<finrank k N := by have :=hPos hh; omega
    obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPosN
    refine ⟨x,x.property,?_⟩
    change (P.comp (Ui.subtype.comp Ψ.toLinearMap)) x ≠ 0
    rw [hΨ]
    intro hyx
    have hzero := Submodule.disjoint_def.mp hSep x x.property hyx
    exact hx (Subtype.ext hzero)
  have hSep' : Disjoint N (P.comp (Ui.subtype.comp Ψ.toLinearMap)).ker := by rwa [hΨ]
  exact ⟨a,b,Del,z',D,Ψ,Next,Out,N,hb,hWdim,hNdim,hSN₀,hNW,hN₀,hNs,hnz',hSep',
    hNd,hOd,hNi,hOi,hNk,hOk,rfl,hZ,hkill,(fun _=>rfl),hy',hsD,hvD,hrout,hsub⟩

#print axioms actual_short_primary_avoid_1140
end RectangularH3.X2
