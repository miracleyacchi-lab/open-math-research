import CoreFanLiteralRecord199
import CoreFanFiberWithGate199

/-! Combine literal scalar extension and base dominance without
changing the base between the two choices. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial

structure CoreFanBaseWitness199 {p h B E : ℕ} (Q : Type*)
    [Fintype Q] [DecidableEq Q] (core : Fin h ↪ Fin p) where
  M : Fin p → Matrix Q (Fin B) ℂ
  oldX : Fin (p*B-E) → Fin p → ℂ
  oldY : Fin (p*B-E) → Fin B → ℂ
  selectedOnto : Function.Surjective
    (Matrix.of (fun q (v : Fin h × Fin B) => M (core v.1) q v.2)).mulVec
  independent : LinearIndependent ℂ (fun i => productVector196 (oldX i) (oldY i))
  annihilated : ∀ i, coreBlockMap196 (fun j => (M j).mulVecLin)
    (productVector196 (oldX i) (oldY i)) = 0

def coreFanRealizes199 {p s k B h E : ℕ} {Q Y : Type*}
    [Fintype Q] [DecidableEq Q] {core : Fin h ↪ Fin p} (mark : Fin k ↪ Fin p)
    (agrees : CoreFanBaseWitness199 (B:=B) (E:=E) Q core → (Y → ℂ) → Prop)
    (x : ScalarGuardIndex199 mark s Q → ℂ) (y : Y → ℂ) : Prop :=
  ∃ W, agrees W y ∧
  ∃ (S : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
    (L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ))
    (J : Type) (_ : Fintype J)
    (vx : J → Fin p ⊕ Fin s → ℂ) (vy : J → Fin k ⊕ Fin B → ℂ),
    let A := fullCoreMap196 L (Sum.elim (fun j => (W.M j).mulVecLin) S)
    let v := fun i => productVector196 (vx i) (vy i)
    x = literalScalarValue199 (mark:=mark) L ∧
    (∀ l, ∃ j, vx j = Pi.single (.inl (mark l)) 1 ∧ vy j = Sum.elim (Pi.single l 1) 0) ∧
    LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = LinearMap.ker A

theorem coreFan_same_base199 {p s k T B h E : ℕ} {Q Y : Type*}
    [Fintype Q] [DecidableEq Q] (mark : Fin k ↪ Fin p)
    (hT : k≤T) (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    {core : Fin h ↪ Fin p} (hQ : Fintype.card Q=E) (hE : E≤p*B)
    (base : (Y → ℂ) → Prop) (gate : MvPolynomial Y ℂ) (hg : gate ≠ 0)
    (agrees : CoreFanBaseWitness199 (B:=B) (E:=E) Q core → (Y → ℂ) → Prop)
    (_base_open : ∀ B : MvPolynomial Y ℂ, B ≠ 0 → ∃ y, base y ∧ eval y B ≠ 0)
    (_getBase : ∀ y, base y → eval y gate ≠ 0 → ∃ W, agrees W y)
    (P : MvPolynomial (ScalarGuardIndex199 mark s Q ⊕ Y) ℂ) (hp : P ≠ 0) :
    ∃ x y, base y ∧ eval y gate ≠ 0 ∧ coreFanRealizes199 mark agrees x y ∧
      eval (Sum.elim x y) P ≠ 0 := by
  classical
  refine coreFan_fiber_withGate199 base (coreFanRealizes199 mark agrees)
    _base_open gate hg ?_ P hp
  intro y hy hgy B hB
  obtain ⟨W,hw⟩ := _getBase y hy hgy
  obtain ⟨S,L,J,hJ,vx,vy,hGuard,hMarks,hInd,hKer⟩ :=
    coreFan_literal_record199 mark hT cap extra W.M core W.selectedOnto
      B hB W.oldX W.oldY W.independent W.annihilated (Fintype.card_fin _) hQ hE
  exact ⟨literalScalarValue199 L,⟨W,hw,S,L,J,hJ,vx,vy,rfl,hMarks,hInd,hKer⟩,hGuard⟩

#print axioms coreFan_same_base199
end RectangularH3.FortyEight.SmallWide
