import EvenDivisorMixedPhysical1630
import EvenDivisorPaperPhysical1302
import FourMarkedFrameCore1405
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Read the actual tangent equation in a single chosen quotient. Both
contractions apply to the very same physical functional and velocity. -/
theorem physical_eq24_source_read1716 {a B c r m k l q : ℕ}
    (J : Fin m ↪ Fin r) (T : Fin r → ℂ)
    (ζ : Fin m → Fin l → ℂ) (Y : Matrix (Fin B) (Fin m) ℂ)
    (G : Fin q → Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (P : Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (F : (Fin l → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (X : Fin m → Fin q → Fin k → ℂ)
    (e1 e2 e : Fin a → ℂ) (E : Fin q → Fin a → ℂ)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin B → ℂ) (z : Fin r → Fin c → ℂ)
    (u : ℕ) (ε lam : ℂ) (hlam : lam ≠ 0) (ht : Function.Injective (T ∘ J))
    (hy : ∀ j b, y (J j) b = Y b j)
    (hPlane : ∀ j h, x (J j) h = e1 h + T (J j) * e2 h)
    (Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ)
    (hG : ∀ i g (v : Fin B → ℂ),
      Φ (fun (h,b,f) => E g h * v b * z (J i) f) =
        dotProduct (X i g) (fun r => ∑ b, G g r (0,b) * v b))
    (hP : ∀ i (v : Fin B → ℂ),
      Φ (fun (h,b,f) => e h * v b * z (J i) f) =
        dotProduct (F (ζ i)) (fun r => ∑ b, P r (0,b) * v b))
    (hOrd : ∀ i g, Φ (fun (h,b,f) => E g h * Y b i * z (J i) f) = 0)
    (hOrdE : ∀ i, Φ (fun (h,b,f) => e h * Y b i * z (J i) f) = 0)
    (hTan : ∀ i (w : Fin m → ℂ), Y.mulVec w = 0 →
      Φ ((tangentMatrix (fun j h => x j h + lam * ((∑ g, E g h * T j^2) + ε * e h * T j^u))
        y z).mulVec
        (evenDivisorDependency1225 T (Function.extend J w (fun _ => 0)) e2 y z (J i))) = 0) :
    let t := T ∘ J
    ∀ i (v : Fin m → ℂ), Y.mulVec v = 0 →
      (∑ g, dotProduct (X i g) (fun r => ∑ b, G g r (0,b) *
        (Y.mulVec (fun j => t j * v j)) b)) +
        ε * dotProduct (F (ζ i)) (fun r => ∑ b, P r (0,b) *
          markedMoment1405 t Y (fun _ : Fin 1 => v) u 0 i b) = 0 := by
  classical
  dsimp only
  intro i v hv
  let W := Function.extend J v (fun _ => 0)
  have hOld (j : Fin r) (hj : W j ≠ 0) : ∃ s, J s=j := by
    by_contra hn
    exact hj (Function.extend_apply' _ _ _ hn)
  have hY (b : Fin B) : ∑ j, W j * y j b = 0 := by
    rw [paper_extend_sum1302 J v (fun j => y j b)]
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, hy, mul_comm] using congrFun hv b
  have hOrd' (g : Fin q) : Φ (fun (h,b,f) => E g h * y (J i) b * z (J i) f) = 0 := by
    simpa only [hy] using hOrd i g
  have hOrdE' : Φ (fun (h,b,f) => e h * y (J i) b * z (J i) f) = 0 := by
    simpa only [hy] using hOrdE i
  have hh := mixed_power_physical1630 T W e1 e2 e E x y z (J i) u ε lam hlam (hPlane i)
    (fun j hj => by obtain ⟨s,rfl⟩ := hOld j hj; exact hPlane s)
    (fun j hji hj hs => by
      obtain ⟨s,rfl⟩ := hOld j hj
      exact hji (congrArg J (ht hs)))
    hY Φ hOrd' hOrdE' (hTan i v hv)
  have hsum (f : Fin r → ℂ) (b : Fin B) :
      (∑ j, f j * W j * y j b) = ∑ j, f (J j) * v j * Y b j := by
    calc
      _ = ∑ j, W j * (f j * y j b) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [paper_extend_sum1302 J v (fun j => f j * y j b)]
        apply Finset.sum_congr rfl
        intro j _
        rw [hy]
        ring
  simp_rw [hsum] at hh
  let t := T ∘ J
  have hPow (j : Fin m) :
      evenDivisorCompletedPower1302 T (J i) (J j) u = evenDivisorCompletedPower1302 t i j u := rfl
  simp_rw [hPow] at hh
  have hV (b : Fin B) : (∑ j : Fin m, T (J j) * v j * Y b j) = (Y.mulVec (fun j => t j * v j)) b := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [t]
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
