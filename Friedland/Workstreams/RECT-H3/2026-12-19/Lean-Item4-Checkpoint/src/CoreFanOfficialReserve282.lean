import CoreFanOfficialBase271
import CoreFanCommonReserve269

/-! Actual h=q input reaches the joint scalar/graph record construction,
with the reserve size and all quotient dimensions from the official
rank. The three finite receipt packets stay explicit premises. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
noncomputable section
variable {r : Fin 6} {B E a : ℕ}

abbrev FanChartSpace282 (W : FanCommonBase267 r B E) :=
  LinearMap.range (graphProject154 (n:=fanWidth234 (A:=W.A) (C:=W.C) W.e)
    (markedProject156 (fanRosterGeometry234 W.he W.w) W.L (fanHeight230 r+2)))

abbrev FanChartIndex282 (W : FanCommonBase267 r B E) := Fin (finrank ℂ (FanChartSpace282 W))

def fanChartCoord282 (W : FanCommonBase267 r B E) :
    FanChartSpace282 W ≃ₗ[ℂ] (FanChartIndex282 W → ℂ) :=
  (Module.finBasis ℂ (FanChartSpace282 W)).equivFun

abbrev FanScalarIndex282 (W : FanCommonBase267 r B E) (a : ℕ) :=
  ScalarGuardIndex199 (fanMark269 r) (a-fanFirst230 r)
    (Out149 (fanQuotient234 (A:=W.A) (C:=W.C) r W.e))

structure FanReadyRecord282 (r : Fin 6) (B E a : ℕ) where
  W : FanCommonBase267 r B E
  realize : ∀ (P : MvPolynomial (FanScalarIndex282 W a ⊕ FanChartIndex282 W) ℂ), P≠0 →
    ∃ x y, (fanChartCoord282 W).symm y ∈
        coreGraphImage156 (fanRosterGeometry234 W.he W.w) W.L (fanHeight230 r+2) ∧
      coreFanRealizes199 (fanMark269 r) (fun A y =>
        fanGraphAgrees263 (fanRosterGeometry234 W.he W.w) W.L (fanHead257 r)
          W.wide.symm W.marks.symm A ((fanChartCoord282 W).symm y)) x y ∧
      eval (Sum.elim x y) P≠0

theorem fan_ready_from_common282 (W : FanCommonBase267 r B E)
    {T : ℕ} (hT : fanHeight230 r+2≤T) (cap : T*fanHeight230 r≤B)
    (extra : ReserveCell192 (fanMark269 r) ↪ Fin (a-fanFirst230 r) × Fin (T-(fanHeight230 r+2)))
    (hE : E≤fanFirst230 r*B) : Nonempty (FanReadyRecord282 r B E a) :=
  ⟨⟨W,fun P hp => fan_common_reserve269 W hT cap extra hE (fanChartCoord282 W) P hp⟩⟩

theorem fan_official_ready282 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (cert : ∀ i : Fin fanReceiptKeys232.length, fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ r u, u ∈ fanVertices230 r → ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h))
    (seed : ∀ r u, u ∈ fanVertices230 r → ∀ hu : fanDim230 r u ≤ fanFirst230 r*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 r*u.1-fanDim230 r u)
          (fanFirst230 r) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 r)).mulVec)) :
    Nonempty (FanReadyRecord282 (fanChooseRow235 q b) (b-(q+2)) (deficit a b c) a) := by
  obtain ⟨hr,⟨W⟩,hT,cap,_,hextra⟩ := fan_actual_common271 s ha ha' hb hc he hq hh cert valid seed
  let r := fanChooseRow235 q b
  let B := b-(q+2)
  have hqu : q≤8 := by
    have h : ∀ r : Fin 6, fanHeight230 r≤8 := by decide +kernel
    rw [←hr]
    exact h r
  have hB : 0<B := by dsimp [B]; omega
  have hdiv : (deficit a b c+B-1)/B < q+1 := by
    dsimp [B]
    rw [hh]
    exact Nat.lt_succ_self q
  have hE := (Nat.div_lt_iff_lt_mul hB).mp hdiv
  rw [Nat.add_mul,one_mul] at hE
  have hp : q≤fanFirst230 r := by
    have h : ∀ r : Fin 6, fanHeight230 r≤fanFirst230 r := by decide +kernel
    rw [←hr]
    exact h r
  have hbound : deficit a b c≤fanFirst230 r*B :=
    (show deficit a b c≤q*B by omega).trans (Nat.mul_le_mul_right _ hp)
  obtain ⟨extra⟩ := hextra (fanMark269 r)
  exact fan_ready_from_common282 W hT cap extra hbound

#print axioms fan_official_ready282
end
end RectangularH3.FortyEight.SmallWide
