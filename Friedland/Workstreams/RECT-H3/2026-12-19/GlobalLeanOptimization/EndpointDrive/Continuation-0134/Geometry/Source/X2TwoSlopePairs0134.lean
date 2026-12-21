import X2SlopeLabelOrbit0113
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The coordinate-pair construction in V24 §8.49. The unused coordinates
remain real labels, but both W and W' have coefficient zero there. -/
namespace RectangularH3.X2

open LinearMap

variable {k A B C : Type*} [Field k]

abbrev PairLabels0134 (A B C : Type*) := (A ⊕ A) ⊕ (B ⊕ C)

def pairedFrame0134 (d : PairLabels0134 A B C → k) :
    ((A → k) × (B → k)) →ₗ[k] (PairLabels0134 A B C → k) where
  toFun v
    | .inl (.inl i) => d (.inl (.inl i)) * v.1 i
    | .inl (.inr i) => d (.inl (.inr i)) * v.1 i
    | .inr (.inl i) => d (.inr (.inl i)) * v.2 i
    | .inr (.inr _) => 0
  map_add' x y := by ext l; rcases l with (a|b); cases a <;> simp [mul_add]; cases b <;> simp [mul_add]
  map_smul' r x := by
    ext l
    rcases l with (a|b)
    · cases a <;> simp [mul_left_comm]
    · cases b <;> simp [mul_left_comm]

def starFrame0134 (s : PairLabels0134 A B C → k) (star : k) :
    (A → k) →ₗ[k] (PairLabels0134 A B C → k) where
  toFun w := pairedFrame0134 (slopeDiagonal0113 s star) (w,0)
  map_add' x y := by
    change pairedFrame0134 _ ((x + y,0) : (A→k) × (B→k)) = _
    simpa only [Prod.mk_add_mk, add_zero] using
      (pairedFrame0134 (slopeDiagonal0113 s star)).map_add ((x,0): (A→k) × (B→k)) (y,0)
  map_smul' r x := by
    change pairedFrame0134 _ ((r • x,0) : (A→k) × (B→k)) = _
    simpa only [Prod.smul_mk, smul_zero, RingHom.id_apply] using
      (pairedFrame0134 (slopeDiagonal0113 s star)).map_smul r ((x,0): (A→k) × (B→k))

private theorem pair_slope_cross_0134 {u v s₀ star : k}
    (hu₀ : u ≠ s₀) (hv₀ : v ≠ s₀) (hustar : u ≠ star) (hvstar : v ≠ star)
    (huv : u ≠ v) (hanchors : s₀ ≠ star) :
    (u-s₀)⁻¹ * (v-star)⁻¹ ≠ (v-s₀)⁻¹ * (u-star)⁻¹ := by
  intro h
  have h1 := sub_ne_zero.mpr hu₀
  have h2 := sub_ne_zero.mpr hv₀
  have h3 := sub_ne_zero.mpr hustar
  have h4 := sub_ne_zero.mpr hvstar
  field_simp [h1,h2,h3,h4] at h
  have hz : (u-v)*(s₀-star)=0 := by
    calc (u-v)*(s₀-star) = (u-s₀)*(v-star) - (v-s₀)*(u-star) := by ring
         _ = 0 := sub_eq_zero.mpr h.symm
  exact (mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr hanchors)) hz

private theorem pair_star_disjoint_0134
    (d ds : PairLabels0134 A B C → k)
    (hminor : ∀ i, d (.inl (.inl i)) * ds (.inl (.inr i)) ≠
      d (.inl (.inr i)) * ds (.inl (.inl i))) :
    Disjoint (LinearMap.range (pairedFrame0134 d))
      (LinearMap.range (pairedFrame0134 ds ∘ₗ
        (LinearMap.id : (A→k) →ₗ[k] (A→k)).prod (0 : (A→k) →ₗ[k] (B→k)))) := by
  refine Submodule.disjoint_def.mpr ?_
  intro z hz hw
  obtain ⟨v,hv⟩ := hz
  obtain ⟨w,hw⟩ := hw
  have hs (i : A) : w i = 0 := by
    have eleft := congrFun (hv.trans hw.symm) ((.inl (.inl i)) : PairLabels0134 A B C)
    have eright := congrFun (hv.trans hw.symm) ((.inl (.inr i)) : PairLabels0134 A B C)
    let l : PairLabels0134 A B C := .inl (.inl i)
    let r : PairLabels0134 A B C := .inl (.inr i)
    change d l * v.1 i = ds l * w i at eleft
    change d r * v.1 i = ds r * w i at eright
    have he : (d l * ds r - d r * ds l) * w i = 0 := by
      calc
        _ = d l * (ds r * w i) - d r * (ds l * w i) := by ring
        _ = 0 := by rw [← eright, ← eleft]; ring
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hminor i))
  have hzero : w = 0 := funext hs
  rw [← hw, hzero, map_zero]

theorem two_slope_pairs_transverse_0134
    (s : PairLabels0134 A B C → k) (s₀ star : k)
    (hs : Function.Injective s) (h₀ : ∀ l, s l ≠ s₀) (hstar : ∀ l, s l ≠ star)
    (ha : s₀ ≠ star) :
    Disjoint (LinearMap.range (pairedFrame0134 (fun _ => 1)))
      (LinearMap.range (starFrame0134 s star)) ∧
    Disjoint (LinearMap.range (pairedFrame0134 (slopeDiagonal0113 s s₀)))
      (LinearMap.range (starFrame0134 s star)) := by
  have hstarEq : starFrame0134 s star =
      pairedFrame0134 (slopeDiagonal0113 s star) ∘ₗ
        (LinearMap.id : (A→k) →ₗ[k] (A→k)).prod (0 : (A→k) →ₗ[k] (B→k)) := by
    apply LinearMap.ext; intro x; rfl
  have hc (i : A) :
      s (.inl (.inl i)) ≠ s (.inl (.inr i)) := fun h => Sum.inl_ne_inr (Sum.inl.inj (hs h))
  rw [hstarEq]
  constructor
  · apply pair_star_disjoint_0134
    intro i h
    simp only [one_mul,slopeDiagonal0113] at h
    have en : s (.inl (.inl i)) - star = s (.inl (.inr i)) - star := inv_injective h.symm
    exact hc i (by simpa only [sub_add_cancel] using congrArg (fun x : k => x+star) en)
  · apply pair_star_disjoint_0134
    intro i
    exact pair_slope_cross_0134 (h₀ _) (h₀ _) (hstar _) (hstar _) (hc i) ha
#print axioms two_slope_pairs_transverse_0134

end RectangularH3.X2
