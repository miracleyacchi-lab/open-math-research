import X2ActualAnyMixedTarget0933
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

theorem x2_collision_target_allg1225
    (d r : ℕ) (hr : r≤d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (s speed : F→K) (z : F→J→K) (anchor : K) (starOpt : Option T) (hNone : starOpt=none → r=d)
    (hs : Function.Injective s) (hAnchor : ∀ b : B,s (.inl b)≠anchor)
    (hAS : ∀ l:T,anchor≠s (.inr l))
    (e : F ≃ (Fin (d-r)⊕Fin r)⊕(Fin (d-r)⊕U)⊕E)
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
      let Jg := (cotypeMixedOwnerFrame2253 v starOpt e NB OB (Own.map (eval x))).mulVecLin
      Function.Injective Jg ∧ Jg.range=Ug ∧
      (∀ l,v (.slope l)=s l) ∧ v .anchor=anchor := by
  let m := Fintype.card (Fin (d-r))+Fintype.card U
  have hCard := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr] at hCard
  have hCap : d+m≤Fintype.card F := by simp only [m,Fintype.card_fin,Fintype.card_sum]; omega
  have hSmall : d-r≤m := by simp [m]
  exact x2_actual_any_mixed_target0933 d r m hr hbudget hgt hCap hSmall s speed z anchor starOpt hNone
    hs hAnchor hAS e rfl Own Next Out x

#print axioms x2_collision_target_allg1225
end RectangularH3.X2
