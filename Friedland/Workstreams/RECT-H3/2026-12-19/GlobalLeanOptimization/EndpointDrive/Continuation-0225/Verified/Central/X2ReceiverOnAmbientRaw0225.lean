import X2FixedReceiverTarget2113
import X2PaperOriginalLabels2159
import X2PaperAmbientReceiver0225

namespace RectangularH3.X2
open Module Submodule LinearMap Matrix MvPolynomial RectangularH3.EarlyTransport46

variable {K B T J A D U C WC : Type} [Field K]
  [Fintype B] [Fintype T] [Fintype A] [Fintype D] [Fintype U] [Fintype C]
  [DecidableEq B] [DecidableEq T]

/-- Realize the g frame on one original six-plane ambient point.
The five pre-existing physical planes j,i,p,g,i.Out are unchanged.
The sixth actual bank g.Out is supplied by the original floor cotype.
The source and scalar slots of g are retained while choosing its
target, before the separately checked fixed SY/Pg normalization. -/
theorem x2_receiver_on_ambient_raw0225 {a b R : ℕ} (_ha : 0<a)
    (G : Equiv.Perm (Fin a)) (idx : Fin 6↪Fin a)
    (hNext : idx 4=finRotate a (idx 3))
    (hOut : idx 5=(G.trans (finRotate a)) (idx 3))
    (X : Fin 5→Submodule K (Fin b→K))
    (hSpan : X 4 ⊔ X 3=⊤)
    (eps : (B⊕T) ≃ A ⊕ (D⊕U) ⊕ C) (star : T)
    :
    let M := balancedOwner100 a R
    let d := fun g=>M g+M (finRotate a g)-b
    let out := G.trans (finRotate a)
    let g := idx 3
    let V₃ := Fin (M (idx 3))
    let V₁ := Fin (M (idx 4))
    let V₂ := Fin (M (idx 5))
    let N := Fin b
    let CN := ((N ↪ (V₃ ⊕ V₁)) × (V₃⊕V₁))
    let CO := ((N ↪ (V₃ ⊕ V₂)) × (V₃⊕V₂))
    let Slot := CotypeOwnerSlot1444 B T J A D U C WC CN CO V₃
    ∀ (x : (Σ u : Fin a, Fin b × Fin (M u))→K) (GO : Submodule K (Fin b→K)) (t : Slot→K),
    (∀ u : Fin 5,((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx u.castSucc)).map (eval x)).mulVecLin.range=X u) →
    ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx 5)).map (eval x)).mulVecLin.range=GO →
    GO⊔X 3=⊤ → finrank K GO=M (idx 5) → Disjoint (X 3⊓X 4) (X 3⊓GO) →
    (∀ u : Fin 5,finrank K (X u)=M (idx u.castSucc)) →
    Fintype.card A=d g →
    Fintype.card (D⊕U)=M g+M (out g)-b →
    M g=Fintype.card (B⊕T) →
    (cotypeOwnerSource1444 t star eps).det≠0 →
    ∃ v : Slot→K,
      let Own := x2LiteralOwnerMatrix0225 (K:=K) (m:=M) (b:=b) (idx 3)
      let Next := x2LiteralOwnerMatrix0225 (K:=K) (m:=M) (b:=b) (idx 4)
      let Out := x2LiteralOwnerMatrix0225 (K:=K) (m:=M) (b:=b) (idx 5)
      let Jg := (cotypeOwnerFrame1444 v star eps
        ((cotypeUniversalIntersection1352 Own Next).map (eval x))
        ((cotypeUniversalIntersection1352 Own Out).map (eval x)) (Own.map (eval x))).mulVecLin
      Function.Injective Jg ∧ Jg.range=X 3 ∧
      cotypeOwnerSource1444 v star eps=cotypeOwnerSource1444 t star eps ∧
      (∀ l,v (.slope l)=t (.slope l)) ∧ (∀ l,v (.speed l)=t (.speed l)) ∧
      (∀ l j,v (.third l j)=t (.third l j)) ∧ v .anchor=t .anchor := by
  intro M d out g V₃ V₁ V₂ N CN CO Slot x GO t hx' hxO hGO hDGO₀ hDis hX hA hB hCard hDet
  have hg : finrank K (X 3)=M g := hX 3
  have hGN : finrank K (X 4)=M (finRotate a g) := by
    have h := hX 4
    change finrank K (X 4)=M (idx 4) at h
    rwa [hNext] at h
  have hDGO : finrank K GO=M (out g) := hDGO₀.trans (congrArg M hOut)
  let Own := x2LiteralOwnerMatrix0225 (K:=K) (m:=M) (b:=b) (idx 3)
  let Next := x2LiteralOwnerMatrix0225 (K:=K) (m:=M) (b:=b) (idx 4)
  let Out := x2LiteralOwnerMatrix0225 (K:=K) (m:=M) (b:=b) (idx 5)
  have hOwn : (Own.map (eval x)).mulVecLin.range=X 3 := hx' 3
  have hNxt : (Next.map (eval x)).mulVecLin.range=X 4 := hx' 4
  have hO : (Out.map (eval x)).mulVecLin.range=GO := hxO
  obtain ⟨v,hv,hRange,hSource,hSlope,hSpeed,hThird,hAnchor⟩ :=
    x2_fixed_receiver_target2113 t star eps Own Next Out x hDet
      (by rw [hOwn,hNxt,sup_comm]; exact hSpan)
      (by rw [hOwn,hO,sup_comm]; exact hGO)
      (by rw [hOwn,hNxt,hO]; exact hDis)
      (by rw [hOwn,hNxt,hg,hGN,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; exact hA)
      (by rw [hOwn,hO,hg,hDGO,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; exact hB)
      (by rw [hOwn,hg]; exact hCard)
  let Jg := (cotypeOwnerFrame1444 v star eps
    ((cotypeUniversalIntersection1352 Own Next).map (eval x))
    ((cotypeUniversalIntersection1352 Own Out).map (eval x)) (Own.map (eval x))).mulVecLin
  have hJg : Jg.range=X 3 := hRange.trans hOwn
  exact ⟨v,hv,hJg,hSource,hSlope,hSpeed,hThird,hAnchor⟩

#print axioms x2_receiver_on_ambient_raw0225
end RectangularH3.X2
