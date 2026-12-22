import ThirdG9NativeSpecialPhysicalLocal1057
import ThirdG9OddReceiverSets1444

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- The same original special recipient certificate occupies a singleton
fibre of the odd receiver partition. All of its exact column indices are
literally retained, with no transfer of a numerical matrix to new labels. -/
theorem g9_special_in_odd_bin1444 {a b R c u s v t : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ha : s≤a) (hb : s≤b) (hu : u%2=0)
    (star : Fin R → Option (Fin c)) (target : Fin R → Finset (Fin c))
    (hTarget : ∀ i j, j∈target i → star i=some (g9OddNativeReceiverBin0857 hc j)) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let P := g9NativeSpecialReceiver0922 hc
    let S := g9NativeSpecialRetained1057 hR hc
    let part := g9NativeSpecialPart1057 hR hc
    let ord := g9RestrictedChronological0453 key S
    ∀ (slot : G8OriginalStarPlacement0245 S.card part),
    (∀ i : Fin S.card, g8_original_star_selector0245 part slot i.val → target (ord i).val={P}) →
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
    let recv := g9OddNativeReceiverBin0857 hc
    let U := G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l (recv P)
    ∃ p : G9SameOriginalRaw0412 a b R → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
        l k rev (g9LiteralBinReceivers0857 recv (recv P))
        (Subtype.val : U → G9Col0412 a b c R E)).map (eval p)).mulVec := by
  classical
  dsimp only
  intro slot hRead hOpen
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let P := g9NativeSpecialReceiver0922 hc
  let E := G9NativeOrderedEdges1034 own key
  let l := fun e : E => (g9_native_weighted_pick1034 own key e).earlier
  let k := fun e : E => (g9_native_weighted_pick1034 own key e).later
  let rev := fun e : E => (g9_native_weighted_pick1034 own key e).reverse
  let recv := g9OddNativeReceiverBin0857 hc
  let mask (i : Fin R) : Option (Fin c) := if star i=some (recv P) then some P else none
  have hm (i : Fin R) (h : target i={P}) : mask i=some P := by
    apply if_pos
    exact hTarget i P (by rw [h]; simp)
  obtain ⟨raw,hraw⟩ := g9_native_special_physical_hlocal1057 hR hc ha hb mask target slot hRead hm hOpen
  have hRows := g9_odd_final_receivers1444 hc hu P (by exact le_rfl)
  rw [hRows]
  let f (e : G9LiteralBinColumns0857 (a:=a) (b:=b) id own mask l P) :
      G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l (recv P) := ⟨e.val,by
    obtain ⟨e,he⟩ := e
    rcases e with ⟨i,e|e|e⟩|e
    · exact congrArg (Option.map recv) he
    · exact congrArg (Option.map recv) he
    · exact congrArg (Option.map recv) he
    · change mask (l e)=some P at he
      change star (l e)=some (recv P)
      by_contra hh
      simp [mask,hh] at he⟩
  refine ⟨raw,?_⟩
  let AA := (g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target) l k rev {P}
    (Subtype.val : G9LiteralBinColumns0857 (a:=a) (b:=b) id own mask l P →
      G9Col0412 a b c R E)).map (eval raw)
  let BB := (g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target) l k rev {P}
    (Subtype.val : G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l (recv P) →
      G9Col0412 a b c R E)).map (eval raw)
  change Function.Surjective BB.mulVecLin
  apply LinearMap.range_eq_top.mp
  have hr : LinearMap.range AA.mulVecLin=⊤ := LinearMap.range_eq_top.mpr hraw
  apply top_unique
  rw [←hr,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro x ⟨q,rfl⟩
  exact ⟨f q,rfl⟩

end
end RectangularH3.ThirdG9
