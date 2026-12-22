import X2ActualMassLabelsKernel1949
import X2ActivePhysicalOwnerSlots2113
import X2FixedReceiverTarget2113
namespace RectangularH3.X2
open Matrix MvPolynomial Module Submodule LinearMap
open scoped BigOperators
variable {K B T J U E N V₁ V₂ V₃ Ω : Type} [Field K] [Infinite K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype N] [DecidableEq N] [Fintype U] [Fintype E]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
local notation "F" => B ⊕ T
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃⊕V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃⊕V₂))

/-- Pointed g: use the actual mass-labelled source bank (including
the possibly nonempty WP) and the true marked slope diagonal, then
read the original receiver intersections at the unchanged point x.
No fictitious star or arbitrary replacement source basis. -/
theorem x2_actual_pointed_receiver_target0338
    (d r m : ℕ) (hr : r≤d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card F) (hSmall : d-r≤m)
    (s speed : F→K) (z : F→J→K) (anchor : K) (star : T)
    (hs : Function.Injective s) (hAnchor : ∀ b : B,s (.inl b)≠anchor)
    (hAS : anchor≠s (.inr star))
    (e : F ≃ (Fin (d-r)⊕Fin r)⊕(Fin (d-r)⊕U)⊕E)
    (hOut : Fintype.card (Fin (d-r))+Fintype.card U=m)
    (Own : Matrix N V₃ (MvPolynomial Ω K))
    (Next : Matrix N V₁ (MvPolynomial Ω K))
    (Out : Matrix N V₂ (MvPolynomial Ω K)) (x : Ω→K) :
    let Ug := (Own.map (eval x)).mulVecLin.range
    let UN := (Next.map (eval x)).mulVecLin.range
    let UO := (Out.map (eval x)).mulVecLin.range
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    Ug ⊔ UN=⊤ → Ug ⊔ UO=⊤ → Disjoint (Ug⊓UN) (Ug⊓UO) →
    Fintype.card (Fin (d-r)⊕Fin r)=finrank K Ug+finrank K UN-finrank K (N→K) →
    Fintype.card (Fin (d-r)⊕U)=finrank K Ug+finrank K UO-finrank K (N→K) →
    finrank K Ug=Fintype.card F →
    ∃ v : CotypeOwnerSlot1444 B T J (Fin (d-r)⊕Fin r) (Fin (d-r)) U E (Fin r) CN CO V₃→K,
      let Jg := (cotypeOwnerFrame1444 v star e NB OB (Own.map (eval x))).mulVecLin
      Function.Injective Jg ∧ Jg.range=Ug ∧ (cotypeOwnerSource1444 v star e).det≠0 ∧
      (∀ l,v (.slope l)=s l) ∧ (∀ l,v (.speed l)=speed l) ∧
      (∀ l j,v (.third l j)=z l j) ∧ v .anchor=anchor := by
  classical
  intro Ug UN UO NB OB hn ho hdis ha hd hm
  obtain ⟨a,b,hb,_,O,hO,hSO,hOW,_,_⟩ :=
    actual_mass_labels_kernel1949 d r m hr hbudget hgt hCap hSmall s anchor _ hs hAnchor hAS
  let A := Fin (d-r)⊕Fin r
  let D := Fin (d-r)
  let w := massStripeW1352 (k:=K) a b
  let wp : D→B→K := fun l=>w (.inl l)
  let wc : Fin r→B→K := fun l=>w (.inr l)
  let lift := nativeBasicLift0203 (K:=K) (B:=B) (E:=T)
  let W := span K (Set.range (lift ∘ w))
  let Ws := span K (Set.range (lift ∘ wp))
  have hIbase : LinearIndependent K w := mass_stripe_primary_independent1352 a b hb
  have hLift : Function.Injective lift := fun x y h=>funext (fun b=>congrFun h (.inl b))
  have hw : LinearIndependent K (lift ∘ w) := hIbase.map' lift (LinearMap.ker_eq_bot.mpr hLift)
  have hwp : LinearIndependent K (lift ∘ wp) := hw.comp Sum.inl Sum.inl_injective
  have hSep (b : B) : s (.inl b)≠s (.inr star) := fun h=>Sum.inl_ne_inr (hs h)
  have hMark (j : D) : markedPhysicalDiagonal1352 s (s (.inr star)) (lift (wp j))∈O := by
    rw [(marked_physical_diagonal_read1352 s (s (.inr star)) hSep).2 _ (fun _ => rfl)]
    exact hSO (Submodule.mem_map_of_mem (subset_span ⟨j,rfl⟩))
  obtain ⟨W₁,W₂,_,_,hCol⟩ :=
    x2_cotype_fixed_mark_coordinates1741 (T:=T) w wp wc
      (fun j=>subset_span ⟨.inl j,rfl⟩) (fun j=>subset_span ⟨.inr j,rfl⟩)
  let WB : Matrix B A K := fun i j=>w j i
  have hLI : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB).col := hw
  have hp : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB * W₁).col := by
    rw [funext hCol]
    exact hwp
  obtain ⟨RO,RR,hSource,_,_⟩ := x2_cotype_fixed_marked_source1616 s star hSep
    (cotypeBasicLift1444 WB) W₁ W O
    (fun j=>subset_span ⟨j,rfl⟩) (fun j=>by rw [hCol]; exact hMark j)
    hLI hp hOW.symm e (hOut.trans hO.symm)
  let t : CotypeOwnerSlot1444 B T J A D U E (Fin r) CN CO V₃→K :=
    x2CotypeLiteralSourceSlots1741 s speed z anchor WB W₁ W₂ RO RR
  have hT : (cotypeOwnerSource1444 t star e).det≠0 := hSource
  obtain ⟨v,hvI,hvR,hVS,hSL,hSP,hZ,hAnc⟩ :=
    x2_fixed_receiver_target2113 t star e Own Next Out x hT hn ho hdis ha hd hm
  refine ⟨v,hvI,hvR,?_,?_,?_,?_,?_⟩
  · rwa [hVS]
  · intro l; exact hSL l
  · intro l; exact hSP l
  · intro l j; exact hZ l j
  · exact hAnc

#print axioms x2_actual_pointed_receiver_target0338
end RectangularH3.X2
