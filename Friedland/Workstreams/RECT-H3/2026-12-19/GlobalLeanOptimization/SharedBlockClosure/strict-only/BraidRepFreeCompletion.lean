import BraidRepRemainderSpec
import BraidRepSharedParity
import SixOneOrdinaryBank142

open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split153
open BraidConcreteAudit BraidRep25Audit BraidRepNearActualAudit BraidCoordinateQuotientAudit
open BraidParityReadbackAudit RectangularH3.FirstAxes.SixOne
namespace BraidRepRemainderSpec
noncomputable section
set_option maxHeartbeats 800000

def sameForeground (y₀ y : ListOf R 100) (z₀ z : ListOf R 185) : Prop :=
  ∀ l, foregroundLabel l → y l=y₀ l ∧ z l=z₀ l

def boxedReceiver (y : Coords 100) (z : Coords 185) : Fin 40 × Fin 64 → ℂ :=
  ordinaryProduct (vecMul y (coordProj 60 40)) (vecMul z (coordProj 121 64))

def g0Space (y : ListOf R 100) (z : ListOf R 185) :
    Submodule ℂ (Ambient 25 100 185) :=
  splitActual ownerAxis y z fullAxis center
    (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor)

def usedFree (i : Fin 1257) : Fin R := freeLabel (Fin.castLE (by decide) i)

/-- The exact finite endpoint once 1303 foreground rows are jointly
realized by a stable callback. Only 1257 of the 1261 free marks are used.
This does not assume their rank or assume GridSpan. -/
theorem g0_finish_receiving_quotient {H : Type*} [Fintype H]
    (hH : Fintype.card H=1303)
    (y₀ : ListOf R 100) (z₀ : ListOf R 185)
    (rawMiddle : H → Coords 100) (rawThird : H → Coords 185)
    (hStable : ∀ y z, sameForeground y₀ y z₀ z → ∀ t,
      box (Pi.single 0 1) (rawMiddle t) (rawThird t) ∈ g0Space y z)
    (hRank : Function.Surjective (Matrix.of fun (t : H) p =>
      boxedReceiver (rawMiddle t) (rawThird t) p).mulVec) :
    ∃ (y : ListOf R 100) (z : ListOf R 185),
      sameForeground y₀ y z₀ z ∧
      (∀ t : H ⊕ Fin 1257,
        box (Pi.single 0 1) (t.elim rawMiddle (y ∘ usedFree))
          (t.elim rawThird (z ∘ usedFree)) ∈ g0Space y z) ∧
      Submodule.span ℂ (Set.range (fun t : H ⊕ Fin 1257 =>
        boxedReceiver (t.elim rawMiddle (y ∘ usedFree))
          (t.elim rawThird (z ∘ usedFree))))=⊤ := by
  let D : Matrix H (Fin 40 × Fin 64) ℂ :=
    Matrix.of fun t p => boxedReceiver (rawMiddle t) (rawThird t) p
  have hbudget : Fintype.card (Fin 40) * Fintype.card (Fin 64) ≤ Fintype.card H+1257 := by
    rw [Fintype.card_fin,Fintype.card_fin,hH]
  obtain ⟨a,b,hab⟩ := actual_active_plus_ordinary (N:=1257) D hRank hbudget
  let e : Fin 1257 ↪ Fin 1261 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
  let a' := Function.extend e a (fun _ => 0)
  let b' := Function.extend e b (fun _ => 0)
  obtain ⟨y,z,hAgree,hFree⟩ := realize_free_marks y₀ z₀ a' b'
  have hy (i : Fin 1257) : vecMul (y (usedFree i)) (coordProj 60 40)=a i := by
    change vecMul (y (freeLabel (e i))) (coordProj 60 40)=a i
    rw [(hFree (e i)).1]
    exact e.injective.extend_apply _ _ _
  have hz (i : Fin 1257) : vecMul (z (usedFree i)) (coordProj 121 64)=b i := by
    change vecMul (z (freeLabel (e i))) (coordProj 121 64)=b i
    rw [(hFree (e i)).2]
    exact e.injective.extend_apply _ _ _
  refine ⟨y,z,hAgree,?_,?_⟩
  · intro t
    cases t with
    | inl t => exact hStable y z hAgree t
    | inr i =>
      exact ordinary_actual schedule primaryColor secondaryColor 0 ownerAxis y z fullAxis
        center (usedFree i) (Pi.single 0 1)
  · have hC : (appendOrdinary Dᵀ a b).col = fun t : H ⊕ Fin 1257 =>
        boxedReceiver (t.elim rawMiddle (y ∘ usedFree)) (t.elim rawThird (z ∘ usedFree)) := by
      funext t p
      cases t with
      | inl t => rfl
      | inr i =>
        change ordinaryProduct (a i) (b i) p =
          ordinaryProduct (vecMul (y (usedFree i)) (coordProj 60 40))
            (vecMul (z (usedFree i)) (coordProj 121 64)) p
        rw [hy,hz]
    rw [←hC,←Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hab

#print axioms g0_finish_receiving_quotient
end
end BraidRepRemainderSpec
