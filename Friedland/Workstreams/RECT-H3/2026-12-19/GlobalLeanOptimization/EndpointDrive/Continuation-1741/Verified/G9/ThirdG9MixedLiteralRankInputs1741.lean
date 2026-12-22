import ThirdG9MixedLiteralReadback1741
import ThirdG9MixedSpecialPaidRank1741
import ThirdG9MixedOrdinaryBookRank1616

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Actual native stock and costs; the named frame reserve is the
incoming donor of this very cycle, not an independently chosen mark. -/
structure G9MixedLiteralCycle1741 {u v t q R c : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) (L m : ℕ) where
  hm : 2≤m
  pay : Fin v → ℕ
  bin : Fin m → Finset (Fin R)
  reserve : Fin m → Fin v
  j : Fin m
  sameDonor : F.d=reserve (g9OddBridgeSource0857 j)
  payLt : ∀ d, pay d<t
  clean : ∀ d, pay d=0 ∨ 3≤pay d
  sep : Pairwise (fun j k => Disjoint (bin j) (bin k))
  res : ∀ i, g9NativeDonorStock0922 F.hR F.tpos (reserve i) (pay (reserve i))⊆bin i
  union : ∀ i, bin i⊆g9DonorUnion0922
    (g9NativeSpecialStock0945 F.hR ::
      (List.finRange v).map (fun d => g9NativeDonorStock0922 F.hR F.tpos d (pay d)))
  chosen : F.chosen⊆bin j
  noSpecial : ∀ x∈F.chosen, F.own x≠F.P
  weight : (∑ i∈F.chosen,g9NativeTwoSizeWeight0945 F.hR F.hc i)=(t-1)*(L-t)/2

structure G9MixedLiteralSpecialBook1741 {u v t q R c : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) (L : ℕ) where
  slot : F.Slot
  legal : ∀ z, (F.shape slot z).legal (max 3 q+1)
  mass : 2*(∑ z,(F.shape slot z).degree)=q*(L-2*t+q+1)-1
  read : ∀ ix : Fin F.WP.card, g8_original_star_selector0245 F.partP slot ix.val →
    F.target (F.ordP ix).val={F.P}

/-- Special-side rank readback on the actual retained book. -/
theorem g9_mixed_literal_rankP1741 {a b L u v t q R c : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) (T : G9MixedLiteralTags1741 F)
    (B : G9MixedLiteralSpecialBook1741 F L)
    (hq : 1≤q) (ha : 2*t+1≤a) (hab : a≤b)
    (hL : L+2=a+b) (hFour : 4*t≤L) (hGap : R+t*(L-t+1)=a*b)
    (hN : t-q+3≤R) (htR : t≤R) : F.RankP a b :=
  g9_mixed_special_paid_rank1741 F.own F.key F.P F.WP F.target F.ht hq F.hqt ha hab hL
    hFour hGap T.count hN htR B.slot B.legal B.mass B.read

/-- Ordinary-side normalized rank. The only transport replaces the
spelled-out incoming-donor expression by the equal native donor field
of this same frame. Its columns and orientation are unchanged. -/
theorem g9_mixed_literal_rankQ1741 {a b L u v t q R c m : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) (C : G9MixedLiteralCycle1741 F L m)
    (ha : 2*t+1≤a) (hab : a≤b) (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (htR : t≤R) (hOdd : ((t-1)*(L-t))%2=1) :
    F.RankQ a b := by
  have hOwn : F.own F.alpha=F.P := (g9_native_special_stock_label0945 F.hR F.hc F.a0).1
  have hVal : (F.own F.alpha).val≤u := by rw [hOwn]; exact le_rfl
  have hAx : F.P≠F.Q := (g9_mixed_receiver_rows1521 F.hc F.hu).1
  have hOpp : F.own F.alpha≠F.Q := fun h => hAx (hOwn.symm.trans h)
  have hR4 : 4≤R := F.four.trans htR
  have hQ := g9_mixed_ordinary_book_rank1616 (I:=Fin (b-1)) (J:=Fin (a-1))
    F.hR F.hc F.four C.hm (Nat.sub_le t q) hL hFour ha hab hR4 hGap
    (Or.inr ⟨Fintype.card_fin _,Fintype.card_fin _⟩) hOdd
    C.pay C.bin C.reserve C.sep C.res C.union C.j F.p F.alpha hVal hOpp
    true F.chosen C.chosen C.noSpecial C.weight
  let changeDonor := fun d : Fin v => {F with d := d}
  have hEq : changeDonor (C.reserve (g9OddBridgeSource0857 C.j))=F :=
    (congrArg changeDonor C.sameDonor.symm).trans (by cases F; rfl)
  rw [←hEq]
  exact hQ

end
end RectangularH3.ThirdG9
