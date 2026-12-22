import ThirdG9NormalizedOwnerTransport1034
import ThirdG9ActualQBridgeRawSection0857

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- Read every coordinate of the same raw Q chart at an arbitrary point.
The distinguished V1 is the original right velocity; V2/W1 keep the
normalization label 1, not the collapsed label or an independent mark. -/
theorem g9_q_raw_payload1207 {a b r u : ℕ} {O I J : Type*}
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (tag : Fin u ⊕ (O ⊕ Fin 3) ↪ Fin r) (p : G9BridgeRaw0453 a b r → ℂ) :
    let x (m : Fin r) (i : Fin a) := p (.inl (.inl (m,i)))
    let y (m : Fin r) (j : Fin b) := p (.inl (.inr (m,j)))
    let X := fun i => x (tag (.inl i))
    let Y := fun i => y (tag (.inl i))
    let L := fun (z : Fin a → ℂ) => g9OwnerTail0453 (g9OwnerHead1034 σ X)
      (g9OwnerFoot1034 σ X) (fun i => z (σ (.inl i))) (fun i => z (σ (.inr i)))
    let R := fun (z : Fin b → ℂ) => g9OwnerTail0453 (g9OwnerHead1034 τ Y)
      (g9OwnerFoot1034 τ Y) (fun i => z (τ (.inl i))) (fun i => z (τ (.inr i)))
    ∀ q : G9BridgeSlot0453 O J I,
      eval p (g9ActualQBridgePull0857 σ τ tag q) =
      match q with
      | .inl (.inl (o,j)) => R (y (tag (.inr (.inl o)))) j
      | .inl (.inr (o,i)) => L (x (tag (.inr (.inl o)))) i
      | .inr (.inl (m,j)) => R (if m=1 then fun h => p (.inr (.inr h))
          else y (tag (.inr (.inr (if m=0 then 0 else 1))))) j
      | .inr (.inr (m,i)) => L (x (tag (.inr (.inr (if m=0 then 0 else 1))))) i := by
  dsimp only
  let own := fun i : Fin u => tag (.inl i)
  have hL (Z : Fin a → MvPolynomial (G9BridgeRaw0453 a b r) ℂ) (i : I) :
      eval p (g9RawLeftTail0453 σ own Z i) =
        g9OwnerTail0453
          (g9OwnerHead1034 σ (fun k j => p (.inl (.inl (own k,j)))))
          (g9OwnerFoot1034 σ (fun k j => p (.inl (.inl (own k,j)))))
          (fun j => eval p (Z (σ (.inl j)))) (fun j => eval p (Z (σ (.inr j)))) i := by
    exact (congrFun (g9_raw_left_tail_eval0453 σ own Z p) i).trans (by rfl)
  have hR (Z : Fin b → MvPolynomial (G9BridgeRaw0453 a b r) ℂ) (i : J) :
      eval p (g9RawRightTail0453 τ own Z i) =
        g9OwnerTail0453
          (g9OwnerHead1034 τ (fun k j => p (.inl (.inr (own k,j)))))
          (g9OwnerFoot1034 τ (fun k j => p (.inl (.inr (own k,j)))))
          (fun j => eval p (Z (τ (.inl j)))) (fun j => eval p (Z (τ (.inr j)))) i := by
    exact (congrFun (g9_raw_right_tail_eval0453 τ own Z p) i).trans (by rfl)
  dsimp [own] at hL hR
  rintro ((⟨o,j⟩|⟨o,i⟩)|(⟨m,j⟩|⟨m,i⟩))
  · simp only [g9ActualQBridgePull0857,hR,eval_X]
  · simp only [g9ActualQBridgePull0857,hL,eval_X]
  · by_cases hm : m=1
    · simp only [g9ActualQBridgePull0857,hm,if_true,hR,eval_X]
    · simp only [g9ActualQBridgePull0857,hm,if_false,hR,eval_X]
  · simp only [g9ActualQBridgePull0857,hL,eval_X]

end
end RectangularH3.ThirdG9
