import CyclicHeadSecant2320
import Mathlib.Tactic.Ring

namespace RectangularH3.G29OneTarget
open MvPolynomial
open scoped BigOperators

variable {a b c r m n : ℕ} {σ G : Type*} [DecidableEq G]

/-- The quotient packet at the origin is achieved by the prescribed
polynomial lift δ=θε. The compensating part uses the *original* next
owner's third-arm columns, never an unproved e_next physical direction. -/
noncomputable def compensatedTailValue2320
    (p : Fin m → Fin r) (pn : Fin n → Fin r)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (V : G → Fin a → ℂ) (η : σ) (t : σ → ℂ) (ε : ℂ)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (tilt : Fin n → Fin a → ℂ)
    (u : Fin m) (w : Fin m → ℂ) (v : Fin n → ℂ)
    (q : TensorIndex a b c) : ℂ :=
  (∑ j, w j * eval t (etaNumerator2258 A center speed (fun g => V g q.1) η u j) *
    t (Yi (p j) q.2.1) * t (Zi (p u) q.2.2)) +
  ε * eval t (etaProduct2258 A center speed η u) *
    (∑ j, v j * tilt j q.1 * t (Yi (pn j) q.2.1) * t (Zi (p u) q.2.2))

theorem compensated_tail_native2320
    (p : Fin m → Fin r) (pn : Fin n → Fin r) (base nextDir : Fin a → ℂ)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (V : G → Fin a → ℂ) (η θ : σ) (t : σ → ℂ) (ε : ℂ)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (x : Fin r → Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (hε : ε ≠ 0) (hθ : t θ ≠ 0) (hη : t η ≠ 0)
    (hsp : Function.Injective speed)
    (hs : Function.Injective (slope2258 A center speed (t η)))
    (hx : ∀ j h, x (p j) h = base h + (t θ * ε) *
        (slope2258 A center speed (t η) j * nextDir h +
          t θ * ((t η * speed j) * V (A j) h)))
    (hxN : ∀ j h, x (pn j) h = nextDir h + (t θ * ε) * tilt j h)
    (u : Fin m) (w : Fin m → ℂ) (v : Fin n → ℂ)
    (hD : eval t (etaProduct2258 A center speed η u) ≠ 0)
    (hCancel : ∀ l, (∑ j, w j * t (Yi (p j) l)) +
      (∑ j, v j * t (Yi (pn j) l)) = 0) :
    compensatedTailValue2320 p pn A center speed V η t ε Yi Zi tilt u w v ∈
      LinearMap.range (tangentMatrix x (fun i l => t (Yi i l)) (fun i k => t (Zi i k))).mulVecLin := by
  let y (j : Fin r) (l : Fin b) := t (Yi j l)
  let z (j : Fin r) (k : Fin c) := t (Zi j k)
  let D := eval t (etaProduct2258 A center speed η u)
  let S := LinearMap.range (tangentMatrix x y z).mulVecLin
  have Hh (j : Fin m) :
      (fun s => eval t (predecessorHead2320 p nextDir A center speed V η θ Yi Zi u j s)) ∈ S :=
    predecessor_head_native2320 p base nextDir A center speed V η θ Yi Zi t x
      (t θ * ε) (mul_ne_zero hθ hε) hη hsp hs hx u j hD
  have H1 := S.sum_mem (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => S.smul_mem (w j) (Hh j))
  have H2 := S.smul_mem D (S.sum_mem (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    S.smul_mem (v j) (third_arm_mem2258 x y z (pn j) (p u))))
  have He :
      t θ • compensatedTailValue2320 p pn A center speed V η t ε Yi Zi tilt u w v =
        (∑ j : Fin m, w j • (fun s => eval t
          (predecessorHead2320 p nextDir A center speed V η θ Yi Zi u j s))) +
        D • (∑ j : Fin n, v j • pureCyclic2258 (x (pn j)) (y (pn j)) (z (p u))) := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply,
      compensatedTailValue2320, predecessorHead2320, map_add, map_mul, eval_C, eval_X,
      pureCyclic2258, hxN, y, z]
    let N (j : Fin m) := eval t (etaNumerator2258 A center speed (fun g => V g q.1) η u j)
    let Y₀ (j : Fin m) := t (Yi (p j) q.2.1)
    let Y₁ (j : Fin n) := t (Yi (pn j) q.2.1)
    let Z := t (Zi (p u) q.2.2)
    let e := nextDir q.1
    let v₁ (j : Fin n) := tilt j q.1
    change t θ * ((∑ j, w j * N j * Y₀ j * Z) +
      ε * D * (∑ j, v j * v₁ j * Y₁ j * Z)) =
      (∑ j, w j * ((D*e+t θ*N j)*Y₀ j*Z)) +
      D*(∑ j, v j*((e+(t θ*ε)*v₁ j)*Y₁ j*Z))
    have hh1 : (∑ j, w j * ((D*e+t θ*N j)*Y₀ j*Z)) =
        (D*e*Z)*(∑ j, w j * Y₀ j) + t θ*(∑ j, w j * N j * Y₀ j * Z) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hh2 : (∑ j, v j*((e+(t θ*ε)*v₁ j)*Y₁ j*Z)) =
        (e*Z)*(∑ j, v j * Y₁ j) + (t θ*ε)*(∑ j, v j * v₁ j * Y₁ j * Z) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hh1,hh2]
    calc
      _ = D*e*Z*((∑ j, w j * Y₀ j)+(∑ j, v j * Y₁ j)) +
          t θ*((∑ j, w j*N j*Y₀ j*Z)+ε*D*(∑ j, v j*v₁ j*Y₁ j*Z)) := by
        rw [show (∑ j, w j * Y₀ j)+(∑ j, v j * Y₁ j)=0 from hCancel q.2.1]
        ring
      _ = _ := by ring
  have H := S.add_mem H1 H2
  rw [← He] at H
  have H' := S.smul_mem (t θ)⁻¹ H
  rw [smul_smul, inv_mul_cancel₀ hθ, one_smul] at H'
  exact H'

#print axioms compensated_tail_native2320
end RectangularH3.G29OneTarget
