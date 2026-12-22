import ThirdG9MixedLiteralFrame1741
import ThirdG9MixedReceiverRows1521
import ThirdG9MixedSpecialTagExact1616
import ThirdG9OddOrdinaryTag1300
import ThirdG9OddNativePairHeads1328
import ThirdG9OddIncomingClean1300

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Exact labels of both native retained books. Their two extra arms
are the same original bridge, with the two chronological directions. -/
structure G9MixedLiteralTags1741 {u v t q R c : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) where
  tagP : Fin (t-q) ⊕ (Fin F.WP.card ⊕ Fin 3) ≃ Fin R
  tagQ : Fin 1 ⊕ (Fin F.WQ.card ⊕ Fin 3) ≃ Fin R
  pAlpha : tagP (.inl F.a0)=F.alpha
  qBeta : tagQ (.inl 0)=F.beta
  ownP : ∀ j, F.own (tagP (.inl j))=F.P
  ownQ : ∀ j, F.own (tagQ (.inl j))=F.Q
  ordP : ∀ j, tagP (.inr (.inl j))=(F.ordP j).val
  ordQ : ∀ j, tagQ (.inr (.inl j))=(F.ordQ j).val
  p0 : tagP (.inr (.inr 0))=F.beta
  q0 : tagQ (.inr (.inr 0))=F.alpha
  p1 : tagP (.inr (.inr 1))=F.last
  q1 : tagQ (.inr (.inr 1))=F.last
  p2 : tagP (.inr (.inr 2))=F.pen
  q2 : tagQ (.inr (.inr 2))=F.pen
  count : F.WP.card=R-(t-q)-3

/-- The allocation's incoming reserve is outside the two heads.
This is proved on the original labelled cycle, not imposed on the
final tangent witness. -/
theorem g9_mixed_literal_tags1741 {u v t q R c m : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) (hm : 2≤m)
    (pay : Fin v → ℕ) (bin : Fin m → Finset (Fin R))
    (reserve : Fin m → Fin v) (j : Fin m)
    (hD : F.d=reserve (g9OddBridgeSource0857 j))
    (hPay : ∀ d, pay d<t) (hClean : ∀ d, pay d=0 ∨ 3≤pay d)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hRes : ∀ i, g9NativeDonorStock0922 F.hR F.tpos (reserve i) (pay (reserve i))⊆bin i)
    (hUnion : ∀ i, bin i ⊆ g9DonorUnion0922
      (g9NativeSpecialStock0945 F.hR ::
        (List.finRange v).map (fun d => g9NativeDonorStock0922 F.hR F.tpos d (pay d)))) :
    Nonempty (G9MixedLiteralTags1741 F) := by
  classical
  have hAx := (g9_mixed_receiver_rows1521 F.hc F.hu).1
  have hAx' : F.P≠F.Q := hAx
  have hOwnα : F.own F.alpha=F.P :=
    (g9_native_special_stock_label0945 F.hR F.hc F.a0).1
  have hOwnβ : F.own F.beta=F.Q := by
    change g9NativeOwner0331 F.hc (F.mark.symm (F.mark (.inl F.p)))=F.Q
    rw [Equiv.symm_apply_apply]
    rfl
  obtain ⟨_,_,_,hIl,hIP,hIQ,hOrd⟩ := g9_odd_incoming_clean1300 F.hR F.hc F.four hm
    pay hPay hClean bin reserve hSep hRes hUnion j F.P F.Q
      (by exact le_rfl) (by exact Nat.le_of_lt F.p.isLt)
  let d := reserve (g9OddBridgeSource0857 j)
  have hi : g9NativeWeightLabel0922 F.hR F.tpos d 1=F.pen :=
    congrArg (fun e => g9NativeWeightLabel0922 F.hR F.tpos e 1) hD.symm
  have hk : g9NativeWeightLabel0922 F.hR F.tpos d 0=F.last :=
    congrArg (fun e => g9NativeWeightLabel0922 F.hR F.tpos e 0) hD.symm
  change F.own (g9NativeWeightLabel0922 F.hR F.tpos d 1)=
    F.own (g9NativeWeightLabel0922 F.hR F.tpos d 0) at hIl
  change F.own (g9NativeWeightLabel0922 F.hR F.tpos d 1)≠F.P at hIP
  change F.own (g9NativeWeightLabel0922 F.hR F.tpos d 1)≠F.Q at hIQ
  change g9NativePhysicalOrder0331 F.hR (g9NativeWeightLabel0922 F.hR F.tpos d 1) <
    g9NativePhysicalOrder0331 F.hR (g9NativeWeightLabel0922 F.hR F.tpos d 0) at hOrd
  rw [hi,hk] at hIl hOrd
  rw [hi] at hIP hIQ
  have hiK : F.pen≠F.last := fun he => by rw [he] at hOrd; exact (lt_irrefl _ hOrd)
  have hβp : F.own F.beta≠F.P := fun h => hAx' (h.symm.trans hOwnβ)
  have hαq : F.own F.alpha≠F.Q := fun h => hAx' (hOwnα.symm.trans h)
  have hβi : F.beta≠F.pen := fun h => hIQ ((congrArg F.own h).symm.trans hOwnβ)
  have hαi : F.alpha≠F.pen := fun h => hIP ((congrArg F.own h).symm.trans hOwnα)
  have hβl : F.beta≠F.last := fun h => hIQ (hIl.trans ((congrArg F.own h).symm.trans hOwnβ))
  have hαl : F.alpha≠F.last := fun h => hIP (hIl.trans ((congrArg F.own h).symm.trans hOwnα))
  obtain ⟨tagP,hHeadP,hOwnP,hTagP,hP0,hP1,hP2,hCount⟩ :=
    g9_mixed_special_three_tag_exact1616 F.hR F.hc F.beta F.last F.pen hβl hβi hiK.symm hβp
      (fun h => hIP (hIl.trans h)) hIP
  obtain ⟨tagQ,hOwnQ,hTagQ,hQ0,hQ1,hQ2,_⟩ :=
    g9_odd_ordinary_tag1300 F.hR F.hc F.p F.alpha F.last F.pen hαl hαi hiK.symm hαq
      (fun h => hIQ (hIl.trans h)) hIQ
  have hHeadQ : tagQ (.inl 0)=F.beta :=
    g9_odd_native_unique_head1352 F.hR F.hc F.p _ (hOwnQ 0)
  exact ⟨⟨tagP,tagQ,hHeadP F.a0,hHeadQ,hOwnP,hOwnQ,hTagP,hTagQ,
    hP0,hQ0,hP1,hQ1,hP2,hQ2,hCount⟩⟩

end
end RectangularH3.ThirdG9
