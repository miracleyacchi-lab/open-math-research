import CoreFanPrivateChart370
import CoreFanOfficialReserve282

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {r : Fin 6} {B E a : ℕ}

abbrev ReadyK371 (W : FanCommonBase267 r B E) := FanChartIndex282 W
abbrev ReadyS371 (W : FanCommonBase267 r B E) (a : ℕ) := FanScalarIndex282 W a
abbrev ReadyH371 (r : Fin 6) := FanSelected346 (fanFirst230 r) (fanHeight230 r+2)
abbrev ReadyI371 (W : FanCommonBase267 r B E) := Col149 (fanWidth234 (A:=W.A) (C:=W.C) W.e)
abbrev ReadyO371 (W : FanCommonBase267 r B E) := Out149 (fanQuotient234 (A:=W.A) (C:=W.C) r W.e)

def readyF371 (W : FanCommonBase267 r B E) :
    FanPrivate344 (ReadyH371 r) (ReadyO371 W) (ReadyI371 W) :=
  fun i => markedMatrix156 (flatCore156 (seedCore156 (fanRosterGeometry234 W.he W.w))) i.val

def readyL371 (W : FanCommonBase267 r B E) :
    ReadyH371 r → Matrix (ReadyI371 W) (ReadyO371 W) ℂ := fun i => W.L i.val

def readyJ371 (W : FanCommonBase267 r B E) :
    LinearMap.range (fanPrivateProject344 (readyF371 W) (readyL371 W)) ≃ₗ[ℂ] (ReadyK371 W → ℂ) :=
  (fanPrivateChart346 (fanRosterGeometry234 W.he W.w) W.L (fanHeight230 r+2)).symm.trans (fanChartCoord282 W)

def readyGood371 (W : FanCommonBase267 r B E) (a : ℕ)
    (x : ReadyS371 W a → ℂ) (y : ReadyK371 W → ℂ) : Prop :=
  (fanChartCoord282 W).symm y ∈
      coreGraphImage156 (fanRosterGeometry234 W.he W.w) W.L (fanHeight230 r+2) ∧
    coreFanRealizes199 (fanMark269 r) (fun A y =>
      fanGraphAgrees263 (fanRosterGeometry234 W.he W.w) W.L (fanHead257 r)
        W.wide.symm W.marks.symm A ((fanChartCoord282 W).symm y)) x y

theorem readyJ_value371 (W : FanCommonBase267 r B E) (y : ReadyK371 W → ℂ) :
    ((readyJ371 W).symm y).val =
      fanRestrict346 (k:=fanHeight230 r+2) ((fanChartCoord282 W).symm y).val := rfl

/-- Keep the original physically realized graph and scalar
record, while hitting a guard in unnormalized private coordinates. -/
theorem fan_ready_restore_guard371 (ready : FanReadyRecord282 r B E a)
    (P : MvPolynomial (ReadyS371 ready.W a ⊕
      (ReadyH371 r × ReadyO371 ready.W × ReadyI371 ready.W)) ℂ) (hP : P ≠ 0) :
    ∃ (x : ReadyS371 ready.W a → ℂ) (y : ReadyK371 ready.W → ℂ)
      (V : ReadyH371 r → Matrix (ReadyI371 ready.W) (ReadyI371 ready.W) ℂ),
      (∀ i, (V i).det ≠ 0) ∧ readyGood371 ready.W a x y ∧
      eval (Sum.elim x (fun b : ReadyH371 r × ReadyO371 ready.W × ReadyI371 ready.W =>
        ((readyF371 ready.W b.1 + ((readyJ371 ready.W).symm y).val b.1)*V b.1)
          b.2.1 b.2.2)) P ≠ 0 := by
  classical
  let W := ready.W
  let Ω := (ReadyS371 W a → ℂ) × (ReadyK371 W → ℂ)
  have hL : ∀ i, readyL371 W i * readyF371 W i = 1 := fun i => W.leftInv i.val i.property
  have hit : ∀ Q : MvPolynomial (ReadyS371 W a ⊕ ReadyK371 W) ℂ, Q ≠ 0 →
      ∃ ω : Ω, readyGood371 W a ω.1 ω.2 ∧ eval (Sum.elim ω.1 ω.2) Q ≠ 0 := by
    intro Q hQ
    obtain ⟨x,y,hImg,hActual,hEval⟩ := ready.realize Q hQ
    exact ⟨(x,y),⟨hImg,hActual⟩,hEval⟩
  obtain ⟨V,ω,hV,hGood,hEval⟩ :=
    fan_private_restore_on_same_witness370 (readyF371 W) (readyL371 W) hL (readyJ371 W)
      (fun ω : Ω => readyGood371 W a ω.1 ω.2) Prod.fst Prod.snd hit P hP
  exact ⟨ω.1,ω.2,V,hV,hGood,hEval⟩

#print axioms readyJ_value371
#print axioms fan_ready_restore_guard371
end
end RectangularH3.FortyEight.SmallWide
