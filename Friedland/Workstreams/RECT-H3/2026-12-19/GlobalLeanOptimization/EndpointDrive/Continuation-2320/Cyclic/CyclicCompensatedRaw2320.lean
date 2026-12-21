import CyclicCompensatedPacket2320
import CyclicOneReceiver2258

namespace RectangularH3.G29OneTarget
open MvPolynomial
open scoped BigOperators

variable {a b c r m n : ℕ} {σ G : Type*} [DecidableEq G]

/-- Actual polynomial packet after the substitution δ=θε. All weights,
including successor compensation, are on the original labelled banks. -/
noncomputable def compensatedTailRaw2320
    (p : Fin m → Fin r) (pn : Fin n → Fin r)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (V : G → Fin a → ℂ) (η ε : σ)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (tilt : Fin n → Fin a → MvPolynomial σ ℂ)
    (u : Fin m) (w : Fin m → MvPolynomial σ ℂ) (v : Fin n → MvPolynomial σ ℂ)
    (q : TensorIndex a b c) : MvPolynomial σ ℂ :=
  (∑ j, w j * etaNumerator2258 A center speed (fun g => V g q.1) η u j *
    X (Yi (p j) q.2.1) * X (Zi (p u) q.2.2)) +
  X ε * etaProduct2258 A center speed η u *
    (∑ j, v j * tilt j q.1 * X (Yi (pn j) q.2.1) * X (Zi (p u) q.2.2))

theorem eval_compensated_tail2320
    (p : Fin m → Fin r) (pn : Fin n → Fin r)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (V : G → Fin a → ℂ) (η ε : σ) (t : σ → ℂ)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (tilt : Fin n → Fin a → MvPolynomial σ ℂ)
    (u : Fin m) (w : Fin m → MvPolynomial σ ℂ) (v : Fin n → MvPolynomial σ ℂ) :
    (fun q => eval t (compensatedTailRaw2320 p pn A center speed V η ε Yi Zi tilt u w v q)) =
      compensatedTailValue2320 p pn A center speed V η t (t ε) Yi Zi
        (fun j h => eval t (tilt j h)) u (fun j => eval t (w j)) (fun j => eval t (v j)) := by
  funext q
  simp only [compensatedTailRaw2320, compensatedTailValue2320, map_add, map_mul, map_sum, eval_X]

theorem compensated_tail_seed_receiver2320
    (p : Fin m → Fin r) (pn : Fin n → Fin r)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (dest : G → Fin a) (η ε : σ) (t : σ → ℂ) (hη : t η = 0) (hε : t ε = 0)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (tilt : Fin n → Fin a → MvPolynomial σ ℂ)
    (u : Fin m) (w : Fin m → MvPolynomial σ ℂ) (v : Fin n → MvPolynomial σ ℂ)
    (q : TensorIndex a b c) :
    eval t (compensatedTailRaw2320 p pn A center speed
      (fun G g => if dest G = g then 1 else 0) η ε Yi Zi tilt u w v q) =
      (if dest (A u) = q.1 then eval t (etaProduct2258 A center speed η u) *
        (∑ j, if j ≠ u ∧ A j = A u then eval t (w j)*t (Yi (p j) q.2.1) else 0)
        else 0) * t (Zi (p u) q.2.2) := by
  rw [show eval t (compensatedTailRaw2320 p pn A center speed
      (fun G g => if dest G = g then 1 else 0) η ε Yi Zi tilt u w v q) = _
    from congrFun (eval_compensated_tail2320 p pn A center speed _ η ε t Yi Zi tilt u w v) q]
  simp only [compensatedTailValue2320, hε, zero_mul, add_zero, ← Finset.sum_mul]
  rw [one_receiver_packet_at_zero2258 A center speed dest η t hη u q.1]

#print axioms eval_compensated_tail2320
#print axioms compensated_tail_seed_receiver2320
end RectangularH3.G29OneTarget
