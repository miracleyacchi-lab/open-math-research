import CoreFanCommonBase267
import CoreFanGraphRecord263
import CoreFanFiniteReserve268

/-! A complete same-chart reserve entrance for h=q: use the chosen
nonlinear seed's exact quotient labels, literal marks and prefix gate.
This is not an incidence/charge theorem. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {r : Fin 6} {B E : ℕ}

def fanMark269 (r : Fin 6) : Fin (fanHeight230 r+2) ↪ Fin (fanFirst230 r) :=
  Fin.castLEEmb ((show ∀ r : Fin 6, fanHeight230 r+2 ≤ fanFirst230 r by decide +kernel) r)

theorem fan_common_reserve269 (W : FanCommonBase267 r B E) {s T : ℕ}
    (hT : fanHeight230 r+2≤T) (cap : T*fanHeight230 r≤B)
    (extra : ReserveCell192 (fanMark269 r) ↪ Fin s × Fin (T-(fanHeight230 r+2)))
    (hE : E≤fanFirst230 r*B)
    {Y : Type} [Fintype Y] [DecidableEq Y]
    (J : LinearMap.range (graphProject154 (n:=fanWidth234 (A:=W.A) (C:=W.C) W.e)
        (markedProject156 (fanRosterGeometry234 W.he W.w) W.L (fanHeight230 r+2))) ≃ₗ[ℂ] (Y → ℂ))
    (P : MvPolynomial (ScalarGuardIndex199 (fanMark269 r) s
          (Out149 (fanQuotient234 (A:=W.A) (C:=W.C) r W.e)) ⊕ Y) ℂ) (hp : P≠0) :
    ∃ x y, J.symm y ∈ coreGraphImage156 (fanRosterGeometry234 W.he W.w) W.L (fanHeight230 r+2) ∧
      coreFanRealizes199 (fanMark269 r)
        (fun A y => fanGraphAgrees263 (fanRosterGeometry234 W.he W.w) W.L (fanHead257 r)
          W.wide.symm W.marks.symm A (J.symm y)) x y ∧
      eval (Sum.elim x y) P≠0 := by
  have hsmall (i : Fin (fanHeight230 r)) : (fanHead257 r i).val < fanHeight230 r+2 := by
    exact i.isLt.trans_le (Nat.le_add_right _ _)
  have hQ : Fintype.card (Out149 (fanQuotient234 (A:=W.A) (C:=W.C) r W.e))=E := by
    rw [Fintype.card_congr W.quotient,Fintype.card_fin]
  exact fan_reserve_graph263 (fanRosterGeometry234 W.he W.w) W.L (fanHead257 r)
    hsmall W.wide.symm W.marks.symm W.headSpan J (fun P hP => W.dense Y J P hP)
    (fanMark269 r) hT cap extra hQ hE P hp

#print axioms fan_common_reserve269
end
end RectangularH3.FortyEight.SmallWide
