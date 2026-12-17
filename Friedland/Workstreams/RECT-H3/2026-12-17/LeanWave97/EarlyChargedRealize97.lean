import PacketFilledCharge
import EarlyChargedChart97
import PacketOverflowOutput
import PacketMixedSuppression

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {a b c r n m d k l f j₀ : ℕ}

theorem charged_values97
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → V97 j₀ →ₗ[ℂ] V97 m)
    (anchor : Fin m → Fin j₀ ↪ Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (u : Fin n → Fin k → ℂ) (z : Fin n → Fin m → ℂ) (q : Fin n → ℂ)
    (i : Fin f) :
    manyAnchored97 R (W (trace i).1) (anchor (trace i).1) (needs u z q (trace i).1) (trace i).2 =
      ∑ t, (∑ j, ∑ p, chargedCoeff97 R W anchor trace i j p * (u t j * z t p)) * q t := by
  classical
  rw [← many_anchor_sum97]
  simp only [chargedCoeff97,ite_mul, zero_mul, Fintype.sum_ite_eq, needs]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem prescribe_charged97
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → V97 j₀ →ₗ[ℂ] V97 m)
    (anchor : Fin m → Fin j₀ ↪ Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (raw : Raw n k l m → ℂ)
    (hRank : Function.Surjective
      ((tests (chargedCoeff97 R W anchor trace)).map (MvPolynomial.eval raw)).mulVec)
    (d : Fin f → ℂ) :
    ∃ q : Fin n → ℂ,
      (∀ j p, ∑ t, raw (t,.inl j) * raw (t,.inr (.inl p)) * q t=0) ∧
      (∀ i, manyAnchored97 R (W (trace i).1) (anchor (trace i).1)
        (needs (fun t j => raw (t,.inl j)) (fun t j => raw (t,.inr (.inr j))) q (trace i).1)
          (trace i).2 = d i) := by
  obtain ⟨q,hq,hd⟩ := extra_from_dependencies _ raw hRank d
  exact ⟨q,hq,fun i => (charged_values97 R W anchor trace _ _ q i).trans (hd i)⟩

/-- The filled rank test produces a genuine isolated ambient crossed
product. No label is duplicated between receiver coefficient rows. The
support test names the live star edges of the chosen physical motion. -/
theorem actual_charged_nonanchor97
    (x f₀ V V' : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s d₀ : Fin r → ℂ)
    (ext : Fin n → Fin r) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a) (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f₀ (inc i)=g) (hs : Function.Injective (s ∘ inc))
    (ho : ∀ j, x (own j)=g)
    (P : Coords b →ₗ[ℂ] Coords k)
    (hP : ∀ Y, P Y=0 → ∃ v : Coords d, Y=∑ j, v j • y (own j))
    (Y : Fin k → Coords b) (Z : Fin l → Coords c)
    (hY : ∀ w : Coords k, P (∑ j, w j • Y j)=w)
    (oy oz : Fin n → Coords d) (raw : Raw n k l m → ℂ)
    (hy : ∀ t, y (ext t) = (∑ j, raw (t,.inl j) • Y j) + ∑ j, oy t j • y (own j))
    (hz : ∀ t, z (ext t) = (∑ j, raw (t,.inr (.inl j)) • Z j) +
      (∑ j, oz t j • z (own j)) + ∑ j, raw (t,.inr (.inr j)) • z (inc j))
    (F : Coords m →ₗ[ℂ] Coords k)
    (hF : ∀ w : Coords m, F w = P (∑ j, w j • y (inc j)))
    (R : Coords k →ₗ[ℂ] Coords m) (hR : ∀ v, F (R v)=v)
    (W : Fin m → V97 j₀ →ₗ[ℂ] V97 m) (hW : ∀ p u, F (W p u)=0)
    (anchor : Fin m → Fin j₀ ↪ Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (hA : ∀ i u q, W i u (anchor i q)=u q)
    (hRank : Function.Surjective
      ((tests (chargedCoeff97 R W anchor trace)).map (MvPolynomial.eval raw)).mulVec)
    (hSupport : ∀ j : Fin m × Fin m, j ∉ Set.range trace →
      (∃ q, j.2=anchor j.1 q) ∨ innerDrift y z s V d₀ (inc j.1) (inc j.2)=0)
    (ℓ : Fin f) (L : Ambient a b c) (α : ℂ) (hα : α≠0)
    (hL : innerDrift y z s V d₀ (inc (trace ℓ).1) (inc (trace ℓ).2) = α • L) :
    L ∈ mixedStage x f₀ V V' y z s d₀ := by
  classical
  obtain ⟨q,hq,hd⟩ := prescribe_charged97 R W anchor trace raw hRank (Pi.single ℓ 1 : Fin f → ℂ)
  let u (t : Fin n) (j : Fin k) := raw (t,.inl j)
  let v (t : Fin n) (j : Fin l) := raw (t,.inr (.inl j))
  let iz (t : Fin n) (j : Fin m) := raw (t,.inr (.inr j))
  let p := incoming_plan inc g hx hf hs
  let w (j : Fin m × Fin m) := manyAnchored97 R (W j.1) (anchor j.1) (needs u iz q j.1) j.2
  have hproj (i : Fin m) : P (∑ j, w (i,j) • y (inc j)) =
      P (∑ t, (q t * iz t i) • ∑ j, u t j • Y j) := by
    rw [← hF, show (fun j => w (i,j))=manyAnchored97 R (W i) (anchor i) (needs u iz q i) from rfl,
      many_anchored_right97 F R hR _ (hW i), map_sum]
    simp_rw [map_smul,hY]
    funext j
    simp only [needs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hc : w ∈ charges x y z f₀ s p :=
    specified_charge x f₀ y z s ext inc own g hx hf hs ho P hP Y Z u v oy oz iz hy hz q hq w hproj
  have hnon : w (trace ℓ) ≠ 0 := by
    change manyAnchored97 R (W (trace ℓ).1) (anchor (trace ℓ).1) (needs u iz q (trace ℓ).1) (trace ℓ).2 ≠ 0
    rw [hd]
    simp
  apply mixed_isolate x f₀ V V' y z s d₀ p w hc (trace ℓ) hnon L α hα hL
  intro j hj
  by_cases hmem : j ∈ Set.range trace
  · obtain ⟨i,rfl⟩ := hmem
    have hi : i ≠ ℓ := fun h => hj (congrArg trace h)
    left
    change manyAnchored97 R (W (trace i).1) (anchor (trace i).1) (needs u iz q (trace i).1) (trace i).2 = 0
    rw [hd]
    simp [hi]
  rcases hSupport j hmem with ⟨q₀, hs⟩ | hs
  · left
    change manyAnchored97 R (W j.1) (anchor j.1) (needs u iz q j.1) j.2 = 0
    rw [hs, many_anchored_zero97 R _ _ (hA _)]
  · exact Or.inr hs

#print axioms actual_charged_nonanchor97
end
end RectangularH3.Packet.Overflow
