import X2NearTaggedRawRead1237
import X2RawGraph0245

namespace RectangularH3.X2
open Matrix MvPolynomial

variable {a b c r : ℕ} {G σ : Type*} {I J H NY NZ : G → Type*}
variable {m n d : G → ℕ} [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)]
variable [∀ g,Fintype (NY g)] [∀ g,DecidableEq (NY g)]
variable [∀ g,Fintype (NZ g)] [∀ g,DecidableEq (NZ g)]

/-- Read the full tagged receiver entries with both normalized
quotients obtained from actual original columns, not supplied as
separately chosen linear maps. The two pivot determinants multiply
the same row. All second/third values are evaluated on one raw point. -/
theorem near_actual_quotient_read1300
    (recv : G → Fin a)
    (Y : Fin r → Fin b → MvPolynomial σ ℂ)
    (Z : Fin r → Fin c → MvPolynomial σ ℂ)
    (ym : ∀ g, NY g → Fin r) (zm : ∀ g, NZ g → Fin r)
    (SY : ∀ g, (Fin b → ℂ) ≃ₗ[ℂ] (NY g → ℂ) × (I g → ℂ))
    (SZ : ∀ g, (Fin c → ℂ) ≃ₗ[ℂ] (NZ g → ℂ) × (J g → ℂ))
    (p : ∀ g, H g → Fin r) (basic : ∀ g, Fin (m g) → H g)
    (pn : ∀ g, Fin (n g) → Fin r)
    (s : ∀ g, H g → MvPolynomial σ ℂ)
    (tilt : ∀ g, Fin (n g) → Fin a → MvPolynomial σ ℂ)
    (w : ∀ g, Fin (d g) → Fin (m g) → MvPolynomial σ ℂ)
    (v : ∀ g, Fin (d g) → Fin (n g) → MvPolynomial σ ℂ)
    (ρ : MvPolynomial σ ℂ) (x : σ → ℂ)
    (hY : ∀ g, ((rawGraphTop0245 (SY g) (Y ∘ ym g)).map (eval x)).det ≠ 0)
    (hZ : ∀ g, ((rawGraphTop0245 (SZ g) (Z ∘ zm g)).map (eval x)).det ≠ 0) :
    let dY := fun g => ((rawGraphTop0245 (SY g) (Y ∘ ym g)).map (eval x)).det
    let dZ := fun g => ((rawGraphTop0245 (SZ g) (Z ∘ zm g)).map (eval x)).det
    let P := fun g => actualNormalizedQuot0203 (SY g) (evalFrame0245 (Y ∘ ym g) x)
      (raw_graph_top_bijective0245 (SY g) (Y ∘ ym g) x (hY g))
    let Q := fun g => actualNormalizedQuot0203 (SZ g) (evalFrame0245 (Z ∘ zm g) x)
      (raw_graph_top_bijective0245 (SZ g) (Z ∘ zm g) x (hZ g))
    ∀ i j, eval x (nearTaggedRawMatrix1237 recv
          (fun g h => rawGraphNumerator0245 (SY g) (Y ∘ ym g) (Y h))
          (fun g h => rawGraphNumerator0245 (SZ g) (Z ∘ zm g) (Z h))
          p basic pn s tilt w v ρ i j) =
      (dY i.1 * dZ i.1) * nearTaggedMatrix1237 recv P Q
        (fun h k => eval x (Y h k)) (fun h k => eval x (Z h k)) p basic pn
        (fun g h => eval x (s g h)) (fun g k h => eval x (tilt g k h))
        (fun g l k => eval x (w g l k)) (fun g l k => eval x (v g l k)) (eval x ρ) i j := by
  intro dY dZ P Q i j
  apply near_tagged_raw_read1237
  · intro g l k
    exact congrFun (raw_graph_numerator_eval0245 (SY g) (Y ∘ ym g) (Y l) x (hY g)) k
  · intro g l k
    exact congrFun (raw_graph_numerator_eval0245 (SZ g) (Z ∘ zm g) (Z l) x (hZ g)) k

#print axioms near_actual_quotient_read1300
end RectangularH3.X2
