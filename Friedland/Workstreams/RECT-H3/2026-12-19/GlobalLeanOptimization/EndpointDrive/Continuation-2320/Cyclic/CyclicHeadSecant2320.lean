import CyclicTangentPackets2258
import CyclicEtaCleared2258
import Mathlib.Tactic.Ring

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped BigOperators

variable {a b c r m : ℕ} {σ G : Type*} [DecidableEq G]

/-- Unweighted predecessor head using the *same* cleared factor as the
weighted kernel packet.  The base term is not removed here. -/
noncomputable def predecessorHead2320
    (p : Fin m → Fin r) (nextDir : Fin a → ℂ)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (V : G → Fin a → ℂ) (η θ : σ)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (u j : Fin m) (s : TensorIndex a b c) : MvPolynomial σ ℂ :=
  (etaProduct2258 A center speed η u * C (nextDir s.1) +
    X θ * etaNumerator2258 A center speed (fun g => V g s.1) η u j) *
    X (Yi (p j) s.2.1) * X (Zi (p u) s.2.2)

theorem predecessor_head_at_theta_zero2320
    (p : Fin m → Fin r) (nextDir : Fin a → ℂ)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (V : G → Fin a → ℂ) (η θ : σ)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (t : σ → ℂ) (ht : t θ = 0) (u j : Fin m) :
    (fun s => eval t (predecessorHead2320 p nextDir A center speed V η θ Yi Zi u j s)) =
      eval t (etaProduct2258 A center speed η u) •
        pureCyclic2258 nextDir (fun l => t (Yi (p j) l)) (fun k => t (Zi (p u) k)) := by
  funext s
  simp only [predecessorHead2320, pureCyclic2258, map_add, map_mul, eval_C, eval_X,
    ht, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem predecessor_head_native2320
    (p : Fin m → Fin r) (base nextDir : Fin a → ℂ)
    (A : Fin m → G) (center : G → ℂ) (speed : Fin m → ℂ)
    (V : G → Fin a → ℂ) (η θ : σ)
    (Yi : Fin r → Fin b → σ) (Zi : Fin r → Fin c → σ)
    (t : σ → ℂ) (x : Fin r → Fin a → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (hη : t η ≠ 0) (hsp : Function.Injective speed)
    (hs : Function.Injective (slope2258 A center speed (t η)))
    (hx : ∀ j h,
      x (p j) h = base h + δ * (slope2258 A center speed (t η) j * nextDir h +
        t θ * ((t η * speed j) * V (A j) h)))
    (u j : Fin m) (hD : eval t (etaProduct2258 A center speed η u) ≠ 0) :
    (fun s => eval t (predecessorHead2320 p nextDir A center speed V η θ Yi Zi u j s)) ∈
      LinearMap.range (tangentMatrix x (fun q i => t (Yi q i)) (fun q k => t (Zi q k))).mulVecLin := by
  classical
  let s := slope2258 A center speed (t η)
  let v (j : Fin m) (h : Fin a) := (t η * speed j) * V (A j) h
  let y (q : Fin r) (i : Fin b) := t (Yi q i)
  let z (q : Fin r) (k : Fin c) := t (Zi q k)
  have hcol : pureCyclic2258 (secantDirection2258 nextDir s v (t θ) j u) (y (p j)) (z (p u)) ∈
      LinearMap.range (tangentMatrix x y z).mulVecLin := by
    have hh := native_secant_packet_mem2258 x y z p base nextDir s v δ (t θ) hδ hs hx u
      (Pi.single j 1)
    simpa only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_smul,
      zero_smul, ite_smul] using hh
  have he :
      (fun q => eval t (predecessorHead2320 p nextDir A center speed V η θ Yi Zi u j q)) =
        eval t (etaProduct2258 A center speed η u) •
         pureCyclic2258 (secantDirection2258 nextDir s v (t θ) j u) (y (p j)) (z (p u)) := by
    funext q
    simp only [predecessorHead2320, pureCyclic2258, map_add, map_mul, eval_C, eval_X,
      Pi.smul_apply, smul_eq_mul, eta_numerator_readback2258 A center speed _
      η t u j hη hsp hD, secantDirection2258, y, z, s, v]
    ring
  rw [he]
  exact (LinearMap.range (tangentMatrix x y z).mulVecLin).smul_mem _ hcol

#print axioms predecessor_head_at_theta_zero2320
#print axioms predecessor_head_native2320
end RectangularH3.G29OneTarget
