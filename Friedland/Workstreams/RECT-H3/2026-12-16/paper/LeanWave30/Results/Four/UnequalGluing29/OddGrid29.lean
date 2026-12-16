import OddTangent29
import OddAmbient29
import OddIntersect29

/-! Unequal-length actual grid endpoint. This is a geometric gluing
theorem; all input data must still be constructed in the arithmetic branches. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open OneSided
open scoped BigOperators
variable {m n l l' c b : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
variable (t : Fin m → ℂ) (T : Fin n → ℂ) (u v : ℕ)
    (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ)
    (z : Fin m → Fin l → ℂ) (z' : Fin n → Fin l' → ℂ)
    (Z : Fin m → Fin c → ℂ) (W : Fin n → Fin c → ℂ)

theorem grid_zero (hit : Function.Injective t) (hiT : Function.Injective T) (hm : 0<m) (hn : 0<n)
    (hy : Dual t T z u y Y) (hY : Dual T t z' v Y y)
    (hz : Complete t T Z W u y Y) (hw : Complete T t W Z v Y y)
    (F : Tensor P c)
    (H : Annihilates F (tilted (e 0) (e 1) (e 2) t u 0) y Z)
    (K : Annihilates F (tilted (e 2) (e 3) (e 0) T v 0) Y W)
    (E : Extra F (e 2) t u y Z) (L : Extra F (e 0) T v Y W) : F=0 := by
  apply Many.Symmetric.basis_injective
  rw [map_zero]
  funext r
  rcases r with ⟨x,p,s⟩
  have h := covered F (e 0) (e 1) (e 2) (e 3) t T u v y Y Z W hiT hn hz z' hY H K E
    (pAxis p) (pAxis s)
  have k := covered F (e 2) (e 3) (e 0) (e 1) T t v u Y y W Z hit hm hw z hy K H L
    (pAxis p) (pAxis s)
  fin_cases x
  · exact k.1
  · exact k.2
  · exact h.1
  · exact h.2

theorem from_pair (hit : Function.Injective t) (hiT : Function.Injective T) (hm : 0<m) (hn : 0<n)
    (hy : Dual t T z u y Y) (hY : Dual T t z' v Y y)
    (hb : Fintype.card P=b) (hc : c=n+l) (hc' : c=m+l') :
    GridSpan 4 b c (m+n) := by
  obtain ⟨Z,W,hz,hw⟩ := intersect t T u y Y z z' v hy hY hc hc'
  obtain ⟨w,_,hw'⟩ := mixed (e 0) (e 1) (e 2) (e 3) t T u v y Y Z W
    Many.Symmetric.basisEval Many.Symmetric.basis_injective hit hiT
    (grid_zero t T u v y Y z z' Z W hit hiT hm hn hy hY hz hw)
  have hr : Fintype.card (Fin m ⊕ Fin n)=m+n := by simp
  exact Twin.transported_grid hb (Fintype.card_fin c) hr
    (Sum.elim (tilted (e 0) (e 1) (e 2) t u w) (tilted (e 2) (e 3) (e 0) T v w))
    (Sum.elim y Y) (Sum.elim Z W)
    (fun F H => hw' F
      ⟨fun i => H.armA (.inl i),fun i => H.armB (.inl i),fun i => H.armC (.inl i)⟩
      ⟨fun i => H.armA (.inr i),fun i => H.armB (.inr i),fun i => H.armC (.inr i)⟩)

theorem from_independent (p : Fin m → P → ℂ) (q : Fin n → P → ℂ)
    (hit : Function.Injective t) (hiT : Function.Injective T) (hm : 0<m) (hn : 0<n)
    (hy : Dual t T z u y Y) (hY : Dual T t z' v q p)
    (hb : Fintype.card P=b) (hc : c=n+l) (hc' : c=m+l') :
    GridSpan 4 b c (m+n) := by
  obtain ⟨r,s,h₀,h₁⟩ := merge t T z u y Y p q z' v hy hY
  exact from_pair t T u v r s z z' hit hiT hm hn h₀ h₁ hb hc hc'

#print axioms grid_zero
#print axioms from_pair
#print axioms from_independent
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
