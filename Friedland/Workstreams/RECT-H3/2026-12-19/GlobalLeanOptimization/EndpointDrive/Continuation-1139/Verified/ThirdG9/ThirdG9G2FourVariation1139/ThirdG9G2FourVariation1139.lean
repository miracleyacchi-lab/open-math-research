import ThirdG9G2ActualFourChart
import Mathlib.LinearAlgebra.Prod

namespace RectangularH3.ThirdG9
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

abbrev G2Point (X Y : Type*) := X × X × X × Y × Y
abbrev G2RowValue (K : Type*) := K × K × K × K

/-- The four G2 equations, with the same $y$ label in all three radial rows. -/
def g2FourRows (F : X →ₗ[K] Y →ₗ[K] K) (p : G2Point X Y) : G2RowValue K :=
  (F p.1 p.2.2.2.1, F p.2.2.1 p.2.2.2.2, F p.2.1 p.2.2.2.1, F p.2.2.1 p.2.2.2.1)

/-- Exact first variation of the four rows. Both terms of the cross-row
product rule use the same variables as the corresponding radial row. -/
def g2FourVariation (F : X →ₗ[K] Y →ₗ[K] K) (p : G2Point X Y) :
    G2Point X Y →ₗ[K] G2RowValue K :=
  let tail₁ := LinearMap.snd K X (X × X × Y × Y)
  let tail₂ := (LinearMap.snd K X (X × Y × Y)).comp tail₁
  let tail₃ := (LinearMap.snd K X (Y × Y)).comp tail₂
  let dx₀ := LinearMap.fst K X (X × X × Y × Y)
  let dx₁ := (LinearMap.fst K X (X × Y × Y)).comp tail₁
  let dx₂ := (LinearMap.fst K X (Y × Y)).comp tail₂
  let dy := (LinearMap.fst K Y Y).comp tail₃
  let dz := (LinearMap.snd K Y Y).comp tail₃
  let r₀ := (F.flip p.2.2.2.1).comp dx₀ + (F p.1).comp dy
  let r₁ := (F.flip p.2.2.2.2).comp dx₂ + (F p.2.2.1).comp dz
  let r₂ := (F.flip p.2.2.2.1).comp dx₁ + (F p.2.1).comp dy
  let r₃ := (F.flip p.2.2.2.1).comp dx₂ + (F p.2.2.1).comp dy
  r₀.prod (r₁.prod (r₂.prod r₃))

theorem g2_four_variation_apply (F : X →ₗ[K] Y →ₗ[K] K) (p d : G2Point X Y) :
    g2FourVariation F p d =
      (F d.1 p.2.2.2.1 + F p.1 d.2.2.2.1,
       F d.2.2.1 p.2.2.2.2 + F p.2.2.1 d.2.2.2.2,
       F d.2.1 p.2.2.2.1 + F p.2.1 d.2.2.2.1,
       F d.2.2.1 p.2.2.2.1 + F p.2.2.1 d.2.2.2.1) := rfl

/-- A polynomial identity, not a Jacobian supplied as an independent
hypothesis. The $\epsilon^2$ error is the identical four-row map. -/
theorem g2_four_rows_exact_expansion (F : X →ₗ[K] Y →ₗ[K] K)
    (p d : G2Point X Y) (t : K) :
    g2FourRows F (p + t • d) =
      g2FourRows F p + t • g2FourVariation F p d + (t*t) • g2FourRows F d := by
  have hb (x dx : X) (y dy : Y) :
      F (x+t•dx) (y+t•dy) =
        F x y + t*(F dx y + F x dy) + (t*t)*F dx dy := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  change (F (p.1+t•d.1) (p.2.2.2.1+t•d.2.2.2.1),
          F (p.2.2.1+t•d.2.2.1) (p.2.2.2.2+t•d.2.2.2.2),
          F (p.2.1+t•d.2.1) (p.2.2.2.1+t•d.2.2.2.1),
          F (p.2.2.1+t•d.2.2.1) (p.2.2.2.1+t•d.2.2.2.1)) = _
  rw [hb, hb, hb, hb]
  rfl

/-- Four genuinely independent linearized G2 equations at every doubly
nonradical point. The chosen correction keeps the retained label y fixed,
and the cross-row correction exactly cancels the dx₂ effect at z. -/
theorem g2_four_variation_fixed_retained_surj (F : X →ₗ[K] Y →ₗ[K] K)
    (p : G2Point X Y) (e₀ : X) (g₀ : Y)
    (he₀ : F e₀ p.2.2.2.1 ≠ 0) (hg₀ : F p.2.2.1 g₀ ≠ 0)
    (v : G2RowValue K) :
    ∃ d : G2Point X Y, d.2.2.2.1 = 0 ∧ g2FourVariation F p d = v := by
  let e := (F e₀ p.2.2.2.1)⁻¹ • e₀
  let g := (F p.2.2.1 g₀)⁻¹ • g₀
  have he : F e p.2.2.2.1 = 1 := by
    change F ((F e₀ p.2.2.2.1)⁻¹ • e₀) p.2.2.2.1 = _
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using inv_mul_cancel₀ he₀
  have hg : F p.2.2.1 g = 1 := by
    change F p.2.2.1 ((F p.2.2.1 g₀)⁻¹ • g₀) = _
    simpa only [map_smul, smul_eq_mul] using inv_mul_cancel₀ hg₀
  rcases v with ⟨v₀,v₁,v₂,v₃⟩
  let q : K := F (v₃ • e) p.2.2.2.2
  refine ⟨(v₀•e,v₂•e,v₃•e,0,(v₁-q)•g),rfl,?_⟩
  rw [g2_four_variation_apply]
  change (F (v₀•e) p.2.2.2.1 + F p.1 0, q + F p.2.2.1 ((v₁-q)•g),
    F (v₂•e) p.2.2.2.1 + F p.2.1 0, F (v₃•e) p.2.2.2.1 + F p.2.2.1 0) = _
  simp [map_smul, LinearMap.smul_apply, smul_eq_mul, he, hg]

theorem g2_four_variation_surjective (F : X →ₗ[K] Y →ₗ[K] K)
    (p : G2Point X Y) (he : ∃ e, F e p.2.2.2.1 ≠ 0)
    (hg : ∃ g, F p.2.2.1 g ≠ 0) : Function.Surjective (g2FourVariation F p) := by
  obtain ⟨e,he⟩ := he
  obtain ⟨g,hg⟩ := hg
  intro v
  obtain ⟨d,_,hd⟩ := g2_four_variation_fixed_retained_surj F p e g he hg v
  exact ⟨d,hd⟩

#print axioms g2_four_rows_exact_expansion
#print axioms g2_four_variation_fixed_retained_surj
#print axioms g2_four_variation_surjective
end RectangularH3.ThirdG9
