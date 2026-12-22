import ThirdG9NativeSpecialHeadTag1057
import ThirdG9PureSingletonTail1057
import ThirdG9NativeWideSpecialRawOpen1057
import ThirdG9NativeOrderedEdges1034
import ThirdG9StepBMaskedBins0857

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- Exact physical unbridged special-bin consumer: its selected raw
open uses the same chronological selector as the allocated masks.
The columns are literal native picks and radial/owner columns. -/
theorem g9_native_special_physical_hlocal1057 {a b R c u s v t : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ha : s≤a) (hb : s≤b)
    (star : Fin R → Option (Fin c)) (target : Fin R → Finset (Fin c)) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let P := g9NativeSpecialReceiver0922 hc
    let S := g9NativeSpecialRetained1057 hR hc
    let part := g9NativeSpecialPart1057 hR hc
    let ord := g9RestrictedChronological0453 key S
    ∀ (slot : G8OriginalStarPlacement0245 S.card part),
    (∀ i : Fin S.card, g8_original_star_selector0245 part slot i.val → target (ord i).val={P}) →
    (∀ i, target i={P} → star i=some P) →
    (Contact.Generic (fun w : ((Fin S.card × Fin (a-s)) ⊕ (Fin S.card × Fin (b-s))) → ℂ =>
      ∀ M : Matrix (Fin (a-s)) (Fin (b-s)) ℂ,
        let X := fun i j => w (.inl (i,j))
        let Y := fun i j => w (.inr (i,j))
        G7OriginalDiagonal M X Y →
        G7OriginalBlockStar M part (g8_original_star_selector0245 part slot) X Y → M=0)) →
    let E := G9NativeOrderedEdges1034 own key
    let l := fun e : E => (g9_native_weighted_pick1034 own key e).earlier
    let k := fun e : E => (g9_native_weighted_pick1034 own key e).later
    let rev := fun e : E => (g9_native_weighted_pick1034 own key e).reverse
    let U := G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l P
    ∃ p : G9SameOriginalRaw0412 a b R → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
        l k rev {P} (Subtype.val : U → G9Col0412 a b c R E)).map (eval p)).mulVec := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let P := g9NativeSpecialReceiver0922 hc
  let S := g9NativeSpecialRetained1057 hR hc
  let part := g9NativeSpecialPart1057 hR hc
  let ord := g9RestrictedChronological0453 key S
  let E := G9NativeOrderedEdges1034 own key
  let l := fun e : E => (g9_native_weighted_pick1034 own key e).earlier
  let k := fun e : E => (g9_native_weighted_pick1034 own key e).later
  let rev := fun e : E => (g9_native_weighted_pick1034 own key e).reverse
  let U := G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l P
  intro slot hSelect hStar hOpen
  obtain ⟨raw,hTail⟩ := hOpen.nonempty
  let X (i : Fin S.card) (j : Fin (a-s)) := raw (.inl (i,j))
  let Y (i : Fin S.card) (j : Fin (b-s)) := raw (.inr (i,j))
  let σ : Fin s ⊕ Fin (a-s) ≃ Fin a := finSumFinEquiv.trans (finCongr (by omega))
  let τ : Fin s ⊕ Fin (b-s) ≃ Fin b := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨tag,hHead,hOrd⟩ := g9_native_special_head_tag1057 hR hc
  have hOwn (i : Fin s) : own (tag (.inl i))=P := by
    rw [hHead]
    exact (g9_native_special_stock_label0945 hR hc i).1
  have hRead (i : Fin S.card) : part i.val=own (ord i).val := by
    change (if hj : i.val<S.card then own (ord ⟨i.val,hj⟩).val else P)=own (ord i).val
    rw [dif_pos i.isLt]
  refine g9_pure_singleton_tail_hlocal1057 σ τ tag P own (g9LiteralMaskedExtra0857 target)
    l k rev (Subtype.val : U → G9Col0412 a b c R E) part
    (g8_original_star_selector0245 part slot) X Y hOwn ?_ ?_ ?_ ?_ hTail
  · intro i j
    exact ⟨⟨.inl (tag (.inl i),.inl j),congrArg some (hOwn i)⟩,rfl⟩
  · intro i j
    exact ⟨⟨.inl (tag (.inl i),.inr (.inl j)),congrArg some (hOwn i)⟩,rfl⟩
  · intro i
    exact ⟨⟨.inl (tag (.inr i),.inr (.inr P)),rfl⟩,rfl⟩
  · intro i j hij hs hc'
    have ht := hSelect i hs
    obtain ⟨⟨e,hem,he⟩,⟨f,hfm,hf⟩⟩ :=
      g9_native_ordered_bin_edges1034 (a:=a) (b:=b) own key S part hRead id star P i j hij hc'
        (hStar (ord i).val ht)
    have hval (g : E)
        (hg : (if rev g then (k g,l g) else (l g,k g))=((ord i).val,(ord j).val) ∨
              (if rev g then (k g,l g) else (l g,k g))=((ord j).val,(ord i).val)) :
        g9LiteralMaskedExtra0857 target (l g) P=1 := by
      -- Both constructed directions have the same earlier mark.
      have hEarlier := (g9_native_weighted_pick1034 own key g).precedes
      have hKey := g9_restricted_chronological_key_strict0453 key S hij
      have hl : l g=(ord i).val := by
        rcases hg with hg|hg <;> cases hv : rev g <;>
          simp [hv] at hg
        · exact hg.1
        · change (key (l g)).val < (key (k g)).val at hEarlier
          rw [hg.2,hg.1] at hEarlier
          exact (not_lt_of_ge (Nat.le_of_lt hKey) hEarlier).elim
        · change (key (l g)).val < (key (k g)).val at hEarlier
          rw [hg.1,hg.2] at hEarlier
          exact (not_lt_of_ge (Nat.le_of_lt hKey) hEarlier).elim
        · exact hg.2
      simp [g9LiteralMaskedExtra0857,hl,ht]
    exact ⟨⟨e,⟨.inr e,hem⟩,rfl,hval e (Or.inl he),by rw [hOrd,hOrd]; exact he⟩,
      ⟨f,⟨.inr f,hfm⟩,rfl,hval f (Or.inr hf),by rw [hOrd,hOrd]; exact hf⟩⟩

end
end RectangularH3.ThirdG9
