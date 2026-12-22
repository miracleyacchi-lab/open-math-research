import ThirdG9OddActualPairLocal1328
import ThirdG9OddOrdinaryBookRank1328
import ThirdG9OddNativePairHeads1328
import ThirdG9OddNativeEdge1328
import ThirdG9OddRetainedSelector1328
import ThirdG9OddIncomingClean1300

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- Normal pair in the larger mixed cycle: the incoming source index runs
through all bins including the mixed tail, while row labels use the
unchanged ordinary pair. Both accepted ordinary rank proofs are reused. -/
theorem g9_normal_in_mixed_cycle_local1616 {a b L u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t) (hm : 2≤u/2+1) (hst : s≤t)
    (hL : L+2=a+b) (hFour : 4*t≤L) (ha : 2*t+1≤a) (hab : a≤b)
    (hRCount : 4≤R) (hGap : R+t*(L-t+1)=a*b) (hOdd : ((t-1)*(L-t))%2=1)
    (pay : Fin v → ℕ) (bin : Fin (u/2+1) → Finset (Fin R)) (reserve : Fin (u/2+1) → Fin v)
    (hPay : ∀ d, pay d<t) (hClean : ∀ d, pay d=0 ∨ 3≤pay d)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hRes : ∀ i, g9NativeDonorStock0922 hR (by omega) (reserve i) (pay (reserve i)) ⊆ bin i)
    (hUnion : ∀ i, bin i ⊆ g9DonorUnion0922
       (g9NativeSpecialStock0945 hR ::
          (List.finRange v).map (fun d => g9NativeDonorStock0922 hR (by omega) d (pay d))))
    (j : Fin (u/2)) (left right : Finset (Fin R))
    (hLeft : left⊆bin j.castSucc) (hRight : right⊆bin j.castSucc)
    (hWL : (∑ i∈left,g9NativeTwoSizeWeight0945 hR hc i)=(t-1)*(L-t)/2)
    (hWR : (∑ i∈right,g9NativeTwoSizeWeight0945 hR hc i)=(t-1)*(L-t)/2)
    (target : Fin R → Finset (Fin c)) (star : Fin R → Option (Fin c))
    (hTarget : ∀ i k, k∈target i → star i=some (g9OddNativeReceiverBin0857 hc k)) :
    let p := g9OddNativePairHeadIndex1328 j false
    let q := g9OddNativePairHeadIndex1328 j true
    let P := g9NativeSingletonReceiver0922 hc p
    let Q := g9NativeSingletonReceiver0922 hc q
    let d := reserve (g9OddBridgeSource0857 j.castSucc)
    let i := g9NativeWeightLabel0922 hR (by omega) d 1
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let S := G9NativeOrderedEdges1034 own key
    let l := fun e : S => (g9_native_weighted_pick1034 own key e).earlier
    let k := fun e : S => (g9_native_weighted_pick1034 own key e).later
    let rev := fun e : S => (g9_native_weighted_pick1034 own key e).reverse
    let recv := g9OddNativeReceiverBin0857 hc
    (∀ i∈left, target i={P}) → (∀ i∈right, target i={Q}) → (target i={P,Q}) →
    ∃ raw : G9SameOriginalRaw0412 a b R → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
        l k rev {P,Q} (g9OddPairSelect1328 recv own star l (recv P))).map (eval raw)).mulVec := by
  classical
  dsimp only
  intro hTL hTR hTB
  let p := g9OddNativePairHeadIndex1328 j false
  let q := g9OddNativePairHeadIndex1328 j true
  let P := g9NativeSingletonReceiver0922 hc p
  let Q := g9NativeSingletonReceiver0922 hc q
  let d := reserve (g9OddBridgeSource0857 j.castSucc)
  let i := g9NativeWeightLabel0922 hR (by omega) d 1
  let last := g9NativeWeightLabel0922 hR (by omega) d 0
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let recv := g9OddNativeReceiverBin0857 hc
  let S := G9NativeOrderedEdges1034 own key
  let l := fun e : S => (g9_native_weighted_pick1034 own key e).earlier
  let k := fun e : S => (g9_native_weighted_pick1034 own key e).later
  let rev := fun e : S => (g9_native_weighted_pick1034 own key e).reverse
  let label := g9NativeMarkEquiv0331 u s v t R hR
  let α := label (.inl p)
  let β := label (.inl q)
  obtain ⟨_,_,hPQ,hRecv⟩ := g9_odd_native_pair_axes1328 hc j
  obtain ⟨hOwnα,hOwnβ⟩ := g9_odd_native_pair_head_marks1328 hR hc j
  have hαu : (own α).val<u := by
    rw [show own α=P from hOwnα]
    exact p.isLt
  have hβu : (own β).val<u := by
    rw [show own β=Q from hOwnβ]
    exact q.isLt
  obtain ⟨_,_,_,hOwnIl,hOwnIP,hOwnIQ,hOrd⟩ :=
    g9_odd_incoming_clean1300 hR hc ht hm pay hPay hClean bin reserve hSep hRes
      hUnion j.castSucc P Q (by exact Nat.le_of_lt p.isLt) (by exact Nat.le_of_lt q.isLt)
  have hiLast : i≠last := fun he => by
    change g9NativePhysicalOrder0331 hR i < g9NativePhysicalOrder0331 hR last at hOrd
    rw [he] at hOrd
    exact (lt_irrefl _ hOrd)
  have hβp : own β≠P := fun h => hPQ (h.symm.trans hOwnβ)
  have hαq : own α≠Q := fun h => hPQ (hOwnα.symm.trans h)
  have hβi : β≠i := fun h => hOwnIQ ((congrArg own h).symm.trans hOwnβ)
  have hαi : α≠i := fun h => hOwnIP ((congrArg own h).symm.trans hOwnα)
  have hβl : β≠last := fun h => hOwnIQ (hOwnIl.trans ((congrArg own h).symm.trans hOwnβ))
  have hαl : α≠last := fun h => hOwnIP (hOwnIl.trans ((congrArg own h).symm.trans hOwnα))
  obtain ⟨tagP,hOwnP,hTagP,hP0,hP1,hP2,_⟩ := g9_odd_ordinary_tag1300 hR hc p
    β last i hβl hβi hiLast.symm hβp (fun h => hOwnIP (hOwnIl.trans h)) hOwnIP
  obtain ⟨tagQ,hOwnQ,hTagQ,hQ0,hQ1,hQ2,_⟩ := g9_odd_ordinary_tag1300 hR hc q
    α last i hαl hαi hiLast.symm hαq (fun h => hOwnIQ (hOwnIl.trans h)) hOwnIQ
  have hHeadP : tagP (.inl 0)=α := g9_odd_native_unique_head1352 hR hc p _ (hOwnP 0)
  have hHeadQ : tagQ (.inl 0)=β := g9_odd_native_unique_head1352 hR hc q _ (hOwnQ 0)
  have hRP := g9_odd_ordinary_book_rank1328 (I:=Fin (a-1)) (J:=Fin (b-1)) hR hc ht hm hst
    hL hFour ha hab hRCount hGap (Or.inl ⟨Fintype.card_fin _,Fintype.card_fin _⟩) hOdd
    pay bin reserve hSep hRes hUnion j.castSucc p β hβu hβp false left hLeft hWL
  have hRQ := g9_odd_ordinary_book_rank1328 (I:=Fin (b-1)) (J:=Fin (a-1)) hR hc ht hm hst
    hL hFour ha hab hRCount hGap (Or.inr ⟨Fintype.card_fin _,Fintype.card_fin _⟩) hOdd
    pay bin reserve hSep hRes hUnion j.castSucc q α hαu hαq true right hRight hWR
  obtain ⟨eP,eQ,heL,heK,heR⟩ := g9_odd_native_edge1328 hR hc (by omega) d
  let SP := (((Finset.univ.filter (fun x => own x≠P)).erase β).erase last).erase i
  let SQ := (((Finset.univ.filter (fun x => own x≠Q)).erase α).erase last).erase i
  have hSelP := g9_odd_retained_selector1328 own key SP left P target hTL false
    (fun e => tagP (.inr (.inl e))) hTagP
  have hSelQ := g9_odd_retained_selector1328 own key SQ right Q target hTR true
    (fun e => tagQ (.inr (.inl e))) hTagQ
  let σ : Fin 1 ⊕ Fin (a-1) ≃ Fin a := finSumFinEquiv.trans (finCongr (by omega))
  let τ : Fin 1 ⊕ Fin (b-1) ≃ Fin b := finSumFinEquiv.trans (finCongr (by omega))
  exact g9_odd_actual_pair_local1328 recv (recv P) P Q hPQ rfl hRecv.symm
    own star target hTarget l k rev i last σ τ σ τ tagP.toEmbedding tagQ.toEmbedding 0 0
    (hP0.trans hHeadQ.symm) (hQ0.trans hHeadP.symm) hP1 hQ1 hP2 hQ2
    Subtype.val g9NormalizedNativeL1034 g9NormalizedNativeK1034 (fun e => e.val.2)
    Subtype.val g9NormalizedNativeL1034 g9NormalizedNativeK1034 (fun e => !e.val.2)
    hOwnP hOwnQ (fun e => (hSelP e).1) (fun e => (hSelP e).2.1)
    (fun e => (hSelP e).2.2.1) (fun e => (hSelP e).2.2.2)
    (fun e => (hSelQ e).1) (fun e => (hSelQ e).2.1)
    (fun e => (hSelQ e).2.2.1) (fun e => (hSelQ e).2.2.2)
    eP eQ hTB heL heK heR hRP hRQ

end
end RectangularH3.ThirdG9
