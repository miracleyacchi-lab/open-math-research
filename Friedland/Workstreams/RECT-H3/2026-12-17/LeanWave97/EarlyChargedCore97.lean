import EarlyChargedRealize97
import PacketMixedCore

namespace RectangularH3.Packet.Overflow
open Filter Topology
noncomputable section
variable {a b c r n m d k l f j₀ : ℕ}

theorem actual_charged_core97
    (x f₀ V E : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (d₀ : Fin r → ℂ) (h : Fin r → ℕ) (hh : Function.Injective h)
    (ext : Fin n → Fin r) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a) (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f₀ (inc i)=g) (hi : Function.Injective inc)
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
    (hSupport : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ j : Fin m × Fin m, j ∉ Set.range trace →
      (∃ q, j.2=anchor j.1 q) ∨ innerDrift y z (coreSlope h ρ) V d₀ (inc j.1) (inc j.2)=0)
    (ℓ : Fin f) (L : Ambient a b c)
    (hL : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∃ α : ℂ, α≠0 ∧
      innerDrift y z (coreSlope h ρ) V d₀ (inc (trace ℓ).1) (inc (trace ℓ).2) = α • L) :
    L ∈ mixedCore x y z f₀ d₀ h E V := by
  classical
  have hp : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), Function.Injective (coreSlope h ρ ∘ inc) := by
    refine (usable_slopes h hh (Prod.fst : Fin r × Fin r → Fin r) Prod.snd).mono ?_
    intro ρ hρ i j hij
    by_contra hn
    exact (hρ (inc i,inc j)).elim (fun he => hn (hi he.symm)) (fun he => he hij.symm)
  refine ⟨fun _ => L,tendsto_const_nhds,?_⟩
  filter_upwards [hp,hSupport,hL] with ρ hs hsup hopen
  obtain ⟨α,hα,hrow⟩ := hopen
  exact actual_charged_nonanchor97 x f₀ V (coreVel h E ρ) y z (coreSlope h ρ) d₀
    ext inc own g hx hf hs ho P hP Y Z hY oy oz raw hy hz F hF R hR W hW
    anchor trace hA hRank hsup ℓ L α hα hrow

#print axioms actual_charged_core97
end
end RectangularH3.Packet.Overflow
