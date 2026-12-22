import ThirdG9OrdinaryHeadTag1207
import ThirdG9PureSingletonTail1057
import ThirdG9NativeOrderedEdges1034
import ThirdG9StepBMaskedBins0857

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- The ordinary allocation preserves the original singleton head, all
old radials and both directions at each assigned chronological centre.
The only analytic input is the original retained book's raw rank-open. -/
theorem g9_native_ordinary_physical_hlocal1207 {a b R c u s v t : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ha : 1≤a) (hb : 1≤b) (p : Fin u)
    (star : Fin R → Option (Fin c)) (target : Fin R → Finset (Fin c))
    (chosen : Finset (Fin R)) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let P := g9NativeSingletonReceiver0922 hc p
    let S := Finset.univ.filter (fun i => own i≠P)
    let ord := g9RestrictedChronological0453 key S
    let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else P
    let sel := fun j : ℕ => ∃ i : Fin S.card, i.val=j ∧ (ord i).val∈chosen
    (∀ i ∈ chosen, target i={P}) →
    (∀ i, target i={P} → star i=some P) →
    (Contact.Generic (fun w : ((Fin S.card × Fin (a-1)) ⊕ (Fin S.card × Fin (b-1))) → ℂ =>
      ∀ M : Matrix (Fin (a-1)) (Fin (b-1)) ℂ,
        let X := fun i j => w (.inl (i,j))
        let Y := fun i j => w (.inr (i,j))
        G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y → M=0)) →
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
  let P := g9NativeSingletonReceiver0922 hc p
  let S := Finset.univ.filter (fun i => own i≠P)
  let ord := g9RestrictedChronological0453 key S
  let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else P
  let sel := fun j : ℕ => ∃ i : Fin S.card, i.val=j ∧ (ord i).val∈chosen
  let E := G9NativeOrderedEdges1034 own key
  let l := fun e : E => (g9_native_weighted_pick1034 own key e).earlier
  let k := fun e : E => (g9_native_weighted_pick1034 own key e).later
  let rev := fun e : E => (g9_native_weighted_pick1034 own key e).reverse
  let U := G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l P
  intro hSelect hStar hOpen
  obtain ⟨raw,hTail⟩ := hOpen.nonempty
  let X (i : Fin S.card) (j : Fin (a-1)) := raw (.inl (i,j))
  let Y (i : Fin S.card) (j : Fin (b-1)) := raw (.inr (i,j))
  let σ : Fin 1 ⊕ Fin (a-1) ≃ Fin a := finSumFinEquiv.trans (finCongr (by omega))
  let τ : Fin 1 ⊕ Fin (b-1) ≃ Fin b := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨tag,hOwn,hOrd⟩ := g9_native_ordinary_head_tag1207 hR hc p
  have hRead (i : Fin S.card) : part i.val=own (ord i).val := by
    change (if hj : i.val<S.card then own (ord ⟨i.val,hj⟩).val else P)=own (ord i).val
    rw [dif_pos i.isLt]
  refine g9_pure_singleton_tail_hlocal1057 σ τ tag P own (g9LiteralMaskedExtra0857 target)
    l k rev (Subtype.val : U → G9Col0412 a b c R E) part
    sel X Y hOwn ?_ ?_ ?_ ?_ hTail
  · intro i j
    exact ⟨⟨.inl (tag (.inl i),.inl j),congrArg some (hOwn i)⟩,rfl⟩
  · intro i j
    exact ⟨⟨.inl (tag (.inl i),.inr (.inl j)),congrArg some (hOwn i)⟩,rfl⟩
  · intro i
    exact ⟨⟨.inl (tag (.inr i),.inr (.inr P)),rfl⟩,rfl⟩
  · intro i j hij hs hc'
    obtain ⟨i',hi',hm⟩ := hs
    have hi : i'=i := Fin.ext hi'
    subst i'
    have ht : target (ord i).val={P} := hSelect _ hm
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
      change target (ord i).val={P} at ht
      rw [g9LiteralMaskedExtra0857,hl,ht,if_pos (Finset.mem_singleton_self P)]
    exact ⟨⟨e,⟨.inr e,hem⟩,rfl,hval e (Or.inl he),by rw [hOrd,hOrd]; exact he⟩,
      ⟨f,⟨.inr f,hfm⟩,rfl,hval f (Or.inr hf),by rw [hOrd,hOrd]; exact hf⟩⟩

end
end RectangularH3.ThirdG9
