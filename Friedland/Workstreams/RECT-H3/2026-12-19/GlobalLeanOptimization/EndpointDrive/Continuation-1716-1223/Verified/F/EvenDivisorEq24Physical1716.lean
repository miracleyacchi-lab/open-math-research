import EvenDivisorMixedPhysical1630
import FourMarkedFrameCore1405
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Read the actual tangent equation in a single chosen quotient. Both
contractions apply to the very same physical functional and velocity. -/
theorem physical_eq24_read1716 {a B c m k l q : ℕ}
    (t : Fin m → ℂ) (ζ : Fin m → Fin l → ℂ) (Y : Matrix (Fin B) (Fin m) ℂ)
    (G : Fin q → Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (P : Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (F : (Fin l → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (X : Fin m → Fin q → Fin k → ℂ)
    (e1 e2 e : Fin a → ℂ) (E : Fin q → Fin a → ℂ)
    (x : Fin m → Fin a → ℂ) (z : Fin m → Fin c → ℂ)
    (u : ℕ) (ε lam : ℂ) (hlam : lam ≠ 0) (ht : Function.Injective t)
    (hPlane : ∀ j h, x j h = e1 h + t j * e2 h)
    (Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ)
    (hG : ∀ i g (v : Fin B → ℂ),
      Φ (fun (h,b,f) => E g h * v b * z i f) =
        dotProduct (X i g) (fun r => ∑ b, G g r (0,b) * v b))
    (hP : ∀ i (v : Fin B → ℂ),
      Φ (fun (h,b,f) => e h * v b * z i f) =
        dotProduct (F (ζ i)) (fun r => ∑ b, P r (0,b) * v b))
    (hOrd : ∀ i g, Φ (fun (h,b,f) => E g h * Y b i * z i f) = 0)
    (hOrdE : ∀ i, Φ (fun (h,b,f) => e h * Y b i * z i f) = 0)
    (hTan : ∀ i (w : Fin m → ℂ), Y.mulVec w = 0 →
      Φ ((tangentMatrix (fun j h => x j h + lam * ((∑ g, E g h * t j^2) + ε * e h * t j^u))
        (fun j b => Y b j) z).mulVec
        (evenDivisorDependency1225 t w e2 (fun j b => Y b j) z i)) = 0) :
    ∀ i (v : Fin m → ℂ), Y.mulVec v = 0 →
      (∑ g, dotProduct (X i g) (fun r => ∑ b, G g r (0,b) *
        (Y.mulVec (fun j => t j * v j)) b)) +
        ε * dotProduct (F (ζ i)) (fun r => ∑ b, P r (0,b) *
          markedMoment1405 t Y (fun _ : Fin 1 => v) u 0 i b) = 0 := by
  intro i v hv
  have hY (b : Fin B) : ∑ j, v j * Y b j = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm] using congrFun hv b
  have hh := mixed_power_physical1630 t v e1 e2 e E x (fun j b => Y b j) z i u ε lam hlam
    (hPlane i) (fun j _ => hPlane j) (fun j hj _ hn => hj (ht hn))
    hY Φ (hOrd i) (hOrdE i) (hTan i v hv)
  have hV (b : Fin B) : (∑ j, t j * v j * Y b j) = (Y.mulVec (fun j => t j * v j)) b := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hM (b : Fin B) : (∑ j, evenDivisorCompletedPower1302 t i j u * v j * Y b j) =
      markedMoment1405 t Y (fun _ : Fin 1 => v) u 0 i b := by
    unfold markedMoment1405 evenDivisorCompletedPower1302
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hV, hM, hG, hP] at hh
  exact hh

end
end RectangularH3.EvenDivisor
