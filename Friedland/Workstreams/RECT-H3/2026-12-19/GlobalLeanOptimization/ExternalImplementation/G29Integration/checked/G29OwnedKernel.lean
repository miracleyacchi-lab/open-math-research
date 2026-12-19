import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-! Exact owner-one quotient for G29's block {0,1}, with coordinate zero
as the pivot on each side. No concrete dimensions or data are assumed. -/
namespace RectangularH3.Packet
namespace G29Owned

variable {K : Type*} {m n : ℕ}

section CommRing
variable [CommRing K]

/-- The residual of removing the two arms of owners normalized at zero. -/
def residual (x : Fin (m+1) → K) (y : Fin (n+1) → K) :
    (Fin (m+1) → Fin (n+1) → K) →ₗ[K] (Fin m → Fin n → K) where
  toFun T p q :=
    T p.succ q.succ - x p.succ * T 0 q.succ -
      T p.succ 0 * y q.succ + x p.succ * T 0 0 * y q.succ
  map_add' T U := by
    funext p q
    simp only [Pi.add_apply]
    ring
  map_smul' c T := by
    funext p q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem residual_apply (x : Fin (m+1) → K) (y : Fin (n+1) → K)
    (T : Fin (m+1) → Fin (n+1) → K) (p : Fin m) (q : Fin n) :
    residual x y T p q = T p.succ q.succ - x p.succ * T 0 q.succ -
      T p.succ 0 * y q.succ + x p.succ * T 0 0 * y q.succ := rfl

/-- The two owner-coordinate quotients are taken on one literal product. -/
theorem residual_outer (x u : Fin (m+1) → K) (y v : Fin (n+1) → K)
    (p : Fin m) (q : Fin n) :
    residual x y (fun i j => u i * v j) p q =
      (u p.succ - x p.succ * u 0) * (v q.succ - v 0 * y q.succ) := by
  rw [residual_apply]
  ring

/-- The owner arms are the full second arm and the first arm with its
pivot coefficient set to zero. -/
theorem residual_zero_iff_arms (x : Fin (m+1) → K) (y : Fin (n+1) → K)
    (hx : x 0 = 1) (hy : y 0 = 1) (T : Fin (m+1) → Fin (n+1) → K) :
    residual x y T = 0 ↔
      ∃ (u : Fin (n+1) → K) (v : Fin (m+1) → K),
        v 0 = 0 ∧ ∀ i j, T i j = x i * u j + v i * y j := by
  constructor
  · intro hq
    let u (j : Fin (n+1)) := T 0 j
    let v (i : Fin (m+1)) := T i 0 - x i * T 0 0
    have hv : v 0 = 0 := by simp [v, hx]
    refine ⟨u,v,hv,?_⟩
    intro i j
    refine Fin.cases ?_ (fun p => ?_) i
    · simp [hx,hv,u]
    · refine Fin.cases ?_ (fun q => ?_) j
      · simp only [u,v,hy,mul_one]
        ring
      · have h := congrFun (congrFun hq p) q
        change residual x y T p q = 0 at h
        rw [residual_apply] at h
        change T p.succ q.succ =
          x p.succ * T 0 q.succ + (T p.succ 0-x p.succ*T 0 0) * y q.succ
        calc
          T p.succ q.succ =
              (T p.succ q.succ - x p.succ * T 0 q.succ -
                T p.succ 0 * y q.succ + x p.succ * T 0 0 * y q.succ) +
                (x p.succ * T 0 q.succ + (T p.succ 0-x p.succ*T 0 0) * y q.succ) := by ring
          _ = _ := by rw [h, zero_add]
  · rintro ⟨u,v,hv,hT⟩
    funext p q
    change residual x y T p q = 0
    rw [residual_apply,hT p.succ q.succ,hT 0 q.succ,hT p.succ 0,hT 0 0,hx,hy,hv]
    ring

end CommRing

section Field
variable [Field K]

/-- Kernel reconstruction with the actual unnormalised owner arms,
provided the two coordinate-zero pivots are nonzero. -/
theorem residual_raw_zero_iff_arms (x : Fin (m+1) → K) (y : Fin (n+1) → K)
    (hx : x 0 ≠ 0) (hy : y 0 ≠ 0) (T : Fin (m+1) → Fin (n+1) → K) :
    residual (fun i => x i / x 0) (fun j => y j / y 0) T = 0 ↔
      ∃ (u : Fin (n+1) → K) (v : Fin (m+1) → K),
        v 0 = 0 ∧ ∀ i j, T i j = x i * u j + v i * y j := by
  rw [residual_zero_iff_arms _ _ (div_self hx) (div_self hy)]
  constructor
  · rintro ⟨u,v,hv,hT⟩
    refine ⟨fun j => u j / x 0,fun i => v i / y 0,by simp [hv],?_⟩
    intro i j
    rw [hT i j]
    simp only [div_eq_mul_inv]
    ring
  · rintro ⟨u,v,hv,hT⟩
    refine ⟨fun j => x 0 * u j,fun i => y 0 * v i,by simp [hv],?_⟩
    intro i j
    have hm₁ : (x i / x 0) * (x 0 * u j)=x i * u j := by
      rw [← mul_assoc,div_mul_cancel₀ _ hx]
    have hm₂ : (y 0 * v i) * (y j / y 0)=v i * y j := by
      calc
        _ = v i * ((y j / y 0) * y 0) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hy]
    rw [hm₁,hm₂,hT i j]

end Field
#print axioms residual_outer
#print axioms residual_zero_iff_arms
#print axioms residual_raw_zero_iff_arms
end G29Owned
end RectangularH3.Packet
