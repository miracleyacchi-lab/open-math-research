import PolesOriginalHitLayout
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace RectangularH3.FiveCorePoles
open LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def polesActualHitVector (b c d : Fin 2 → K) (f : Fin 2 → V) : V :=
  (b 0 * (1 + c 0 / d 0)) • f 0 + (b 1 * (1 + c 1 / d 1)) • f 1

private theorem poles_kills_three (l : V →ₗ[K] K) (x y z : V)
    (hs : Submodule.span K ({x,y,z} : Set V) = ⊤)
    (hx : l x = 0) (hy : l y = 0) (hz : l z = 0) : l = 0 := by
  have hs' : Submodule.span K ({x,y,z} : Set V) ≤ LinearMap.ker l := by
    rw [Submodule.span_le]
    intro w hw
    change l w = 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
  ext w
  exact hs' (by rw [hs]; trivial)

theorem poles_extra_kills_actual_hit_vector
    (beta extra : V →ₗ[K] K) (f : Fin 2 → V) (b c d : Fin 2 → K)
    (hd : ∀ i, d i ≠ 0)
    (hp : ∀ i, d i * beta (f i) = -(b i * extra (f i)))
    (hbeta : beta ((c 0+d 0) • f 0 + (c 1+d 1) • f 1) = 0) :
    extra (polesActualHitVector b c d f) = 0 := by
  have hc (i : Fin 2) :
      b i * (1 + c i / d i) * extra (f i) = -((c i+d i) * beta (f i)) := by
    calc
      _ = ((c i + d i) / d i) * (b i * extra (f i)) := by
        field_simp [hd i]; ring
      _ = ((c i + d i) / d i) * (-(d i * beta (f i))) := by rw [hp i]; ring
      _ = _ := by field_simp [hd i]
  simp only [polesActualHitVector,map_add,map_smul,smul_eq_mul] at hbeta ⊢
  rw [hc 0,hc 1,←neg_add,hbeta,neg_zero]

/-- With the real three-vector nondegeneracy guards, the two hits kill each
extra covector. The same target-extra radial, not a separately chosen
radial for each cell, then kills each ordinary covector on its unique hit. -/
theorem poles_original_hit_conormal_zero {n m : ℕ}
    (hm : m≤n+1) (hextra : m=n+1 → 2≤n)
    (beta : Fin n → Fin m → Fin 3 → V →ₗ[K] K)
    (extra : Fin m → V →ₗ[K] K)
    (f : Fin m → Fin 3 → Fin 2 → V)
    (b c d : Fin n → Fin m → Fin 3 → Fin 2 → K)
    (h z zExtra : Fin n → Fin m → Fin 3 → V)
    (hz : Fin m → V)
    (hsp : ∀ u v t, polesHit n m u.val v.val t →
      h u v t = c u v t 0 • f v t 0 + c u v t 1 • f v t 1)
    (hd : ∀ u v t i, d u v t i ≠ 0)
    (hp : ∀ u v t i, d u v t i * beta u v t (f v t i) =
      -(b u v t i * extra v (f v t i)))
    (hsing : ∀ u v t,
      beta u v t (h u v t + (d u v t 0 • f v t 0 + d u v t 1 • f v t 1)) = 0)
    (hextra0 : ∀ v, extra v (hz v) = 0)
    (hhitGuard : ∀ u u' v t t', (u,t) ≠ (u',t') →
      polesHit n m u.val v.val t → polesHit n m u'.val v.val t' →
      Submodule.span K ({hz v,
        polesActualHitVector (b u v t) (c u v t) (d u v t) (f v t),
        polesActualHitVector (b u' v t') (c u' v t') (d u' v t') (f v t')} : Set V) = ⊤)
    (hoffGuard : ∀ u v t, ¬polesHit n m u.val v.val t →
      Submodule.span K ({f v t 0,f v t 1,h u v t} : Set V) = ⊤)
    (honGuard : ∀ u v t, polesHit n m u.val v.val t →
      Submodule.span K ({f v t 0,f v t 1,zExtra u v t} : Set V) = ⊤)
    (hcommonZ : ∀ u v t, zExtra u v t = z u v t)
    (hreserve : ∀ u t, ∑ v : Fin m, beta u v t (z u v t) = 0) :
    (∀ v, extra v = 0) ∧ ∀ u v t, beta u v t = 0 := by
  have hkill (u : Fin n) (v : Fin m) (t : Fin 3)
      (hit : polesHit n m u.val v.val t) :
      extra v (polesActualHitVector (b u v t) (c u v t) (d u v t) (f v t)) = 0 := by
    have hh := hsing u v t
    rw [hsp u v t hit] at hh
    have hs : (c u v t 0 • f v t 0 + c u v t 1 • f v t 1) +
        (d u v t 0 • f v t 0 + d u v t 1 • f v t 1) =
        (c u v t 0+d u v t 0) • f v t 0 + (c u v t 1+d u v t 1) • f v t 1 := by
      simp only [add_smul]
      abel
    rw [hs] at hh
    exact poles_extra_kills_actual_hit_vector _ _ _ _ _ _ (hd u v t) (hp u v t) hh
  have he (v : Fin m) : extra v = 0 := by
    obtain ⟨u,u',t,t',hdiff,h₁,h₂⟩ := poles_original_two_hits v.isLt hm hextra
    exact poles_kills_three _ _ _ _ (hhitGuard u u' v t t' hdiff h₁ h₂)
      (hextra0 v) (hkill u v t h₁) (hkill u' v t' h₂)
  have hplane (u : Fin n) (v : Fin m) (t : Fin 3) (i : Fin 2) :
      beta u v t (f v t i) = 0 := by
    have hh := hp u v t i
    rw [he v] at hh
    simp only [zero_apply,mul_zero,neg_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hd u v t i)
  have hoff (u : Fin n) (v : Fin m) (t : Fin 3)
      (hn : ¬polesHit n m u.val v.val t) : beta u v t = 0 := by
    apply poles_kills_three _ _ _ _ (hoffGuard u v t hn) (hplane u v t 0) (hplane u v t 1)
    simpa only [map_add,map_smul,smul_eq_mul,hplane,mul_zero,add_zero] using hsing u v t
  refine ⟨he,?_⟩
  intro u v t
  by_cases hit : polesHit n m u.val v.val t
  · have hsum := hreserve u t
    rw [Finset.sum_eq_single v] at hsum
    · exact poles_kills_three _ _ _ _ (honGuard u v t hit)
        (hplane u v t 0) (hplane u v t 1) (hcommonZ u v t ▸ hsum)
    · intro w _ hw
      have hn : ¬polesHit n m u.val w.val t := fun hw' =>
        hw (Fin.ext (poles_original_hit_unique_target u.isLt w.isLt v.isLt hm hw' hit))
      rw [hoff u w t hn,zero_apply]
    · simp
  · exact hoff u v t hit

#print axioms poles_extra_kills_actual_hit_vector
#print axioms poles_original_hit_conormal_zero
end RectangularH3.FiveCorePoles
