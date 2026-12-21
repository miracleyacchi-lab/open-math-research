import ThirdG9ActualSpecialBridgeSlotsPay0245
import ThirdG9JoinedOccupiedProjector0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C] {s : ℕ}

/-- The actual special-source labels are assigned once. At any fixed
positive rank r≥2, the proof consumes the same normalized bridge
chart (one shared extension, not two separate recipient charts) on
these original donor fibres. The owner quotient and physical raw
pullback to the complete two-recipient roster remain separate. -/
theorem g9_actual_special_bridge_projector0245
    (part : ℕ → C) (a b t L q R v : ℕ) (eligible : Fin v ↪ C)
    (hFour : 4*t≤L) (hL : L+2=a+b) (hA : 2*t+1≤a) (hAB : a≤b)
    (hGap : R+t*(L-t+1)=a*b)
    (ht : 6≤t) (hq : 1≤q) (htq : q≤t-2)
    (hSizeI : Fintype.card I=a-(t-q)) (hSizeJ : Fintype.card J=b-(t-q))
    (hCount : s=(R-(t-q))-3) (hN : t-q+3≤R)
    (hEligible : ∀ i, t≤g8LiteralFibreLength0245 s part (eligible i))
    (hv : (L-t+1)/2≤v) (hOdd : q*(L-2*t+q+1)%2=1) :
    ∃ slot : G8OriginalStarPlacement0245 s part,
      ∀ (r : ℕ), 2≤r → r≤Fintype.card I →
      let n := s*(Fintype.card I+Fintype.card J)+3*Fintype.card I+2*Fintype.card J
      ∃ (e : G9JoinedCoordinates0245 s I J ≃ Fin n)
        (P : MvPolynomial (Fin n) K), P ≠ 0 ∧
        ∀ (M : Matrix I J K) X Y V W,
          M.rank = r → G7OriginalDiagonal M X Y →
          G7OriginalBlockStar M part (g8_original_star_selector0245 part slot) X Y →
          (∀ i : Fin 3, dotProduct (V i) (M.mulVec (W 0))=0) →
          dotProduct (M.vecMul (V 2)) (W 1)=0 →
          eval (g9JoinedValues0245 X Y V W ∘ e.symm) P = 0 := by
  obtain ⟨slot,hPay⟩ := g9_actual_special_bridge_slots_pay0245 (K:=K) (I:=I) (J:=J)
    part a b t L q R v eligible hFour hL hA hAB hGap ht hq htq hSizeI hSizeJ hCount hN
    hEligible hv hOdd
  refine ⟨slot,?_⟩
  intro r hr hrA
  have hrB : r≤Fintype.card J := by omega
  exact g9_joined_occupied_projector0245 r s hr hrA hrB part
    (g8_original_star_selector0245 part slot) (hPay r hr hrA)

#print axioms g9_actual_special_bridge_projector0245
end RectangularH3.ThirdG9
