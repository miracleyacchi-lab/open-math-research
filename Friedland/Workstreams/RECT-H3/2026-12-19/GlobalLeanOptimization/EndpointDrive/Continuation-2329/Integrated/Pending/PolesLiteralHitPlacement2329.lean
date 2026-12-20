import PolesSimultaneousHit
import PolesCommonExtras2305
import Mathlib.Tactic.Push

namespace RectangularH3.FiveCorePoles
open Matrix
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K]

def polesStart2329 (n m u : ℕ) : Fin 3 → K :=
  ![10*(u:K),20*(u:K),30*(polesHeight n m u:K)]

def polesFirstSixLift2329 (p : Fin 3 → K) : Fin 6 → K :=
  ![(p 1+p 2)/2,(p 1-p 2)/2,p 0/2,p 0/2,0,0]

def polesTargetLast2329 (n m v : ℕ) : Fin 3 → K :=
  if v<n then (polesAxis 2 : Fin 3 → K) - polesStart2329 n m v else ![1,2,0]

def polesBankCoord2329 (t : Fin 3) (j : Fin 2) : Fin 6 :=
  ⟨2*t.val+j.val,by omega⟩

theorem poles_first_six_lift2329 (p : Fin 3 → K) :
    polesFirstSix.mulVec (polesFirstSixLift2329 p) = p := by
  funext i
  fin_cases i <;>
    simp [polesFirstSix,polesFirstSixLift2329,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem poles_literal_columns2329 (t : Fin 3) (j : Fin 2) :
    (polesFirstSix : Matrix (Fin 3) (Fin 6) K).col (polesBankCoord2329 t j) =
      polesPlaneFrame t j := by
  funext i
  fin_cases t <;> fin_cases j <;> fin_cases i <;>
    norm_num [polesBankCoord2329,polesFirstSix,polesPlaneFrame,polesPlaneAxes,polesAxis,Matrix.col]

theorem poles_original_h_readback2329 (n m u v : ℕ) :
    (polesFirstSix.mulVec (polesFirstSixLift2329 (polesStart2329 n m u) : Fin 6 → K)) +
      polesTargetLast2329 n m v = polesPhysicalH n m u v := by
  rw [poles_first_six_lift2329]
  funext i
  by_cases h : v<n
  · fin_cases i <;>
      simp [polesStart2329,polesTargetLast2329,polesPhysicalH,polesHitPoint,polesAxis,h] <;>
      push_cast <;> ring
  · fin_cases i <;>
      simp [polesStart2329,polesTargetLast2329,polesPhysicalH,polesHitPoint,polesAxis,h] <;>
      push_cast <;> ring

/-- Supply b*, x′, and the one actual denominator table from the original
six columns and the literal seventh-column specializations. The residual
equations are precisely the original cotangent equations; no geometric
guard or spare radial is an input. -/
theorem poles_conormal_zero_at_literal_hit_placement2329 [Infinite K] {n m : ℕ}
    (hm : m≤n+1) (hextra : m=n+1 → 2≤n) :
    ∃ (b : Fin 6 → K) (d : Fin n → Fin 3 → Fin 2 → K),
    let ℓ := fun u : Fin n => polesFirstSixLift2329 (polesStart2329 n m u.val)
    let z := fun v : Fin m => polesFirstSix.mulVec b + polesTargetLast2329 n m v.val
    let B := fun u : Fin n => fun t : Fin 3 => fun i : Fin 2 =>
      b (polesBankCoord2329 t i) - ℓ u (polesBankCoord2329 t i)
    (∀ u t i, d u t i ≠ 0) ∧
    ∀ (beta : Fin n → Fin m → Fin 3 → (Fin 3 → K) →ₗ[K] K)
        (extra : Fin m → (Fin 3 → K) →ₗ[K] K),
      (∀ u v t i, d u t i * beta u v t (polesPlaneFrame t i) =
        -(B u t i * extra v (polesPlaneFrame t i))) →
      (∀ u v t, beta u v t
        (polesPhysicalH n m u.val v.val +
         (d u t 0 • polesPlaneFrame t 0 + d u t 1 • polesPlaneFrame t 1))=0) →
      (∀ v, extra v (z v)=0) →
      (∀ u t, ∑ v : Fin m, beta u v t (z v)=0) →
      (∀ v, extra v=0) ∧ ∀ u v t, beta u v t=0 := by
  let ℓ := fun u : Fin n => polesFirstSixLift2329 (polesStart2329 n m u.val) (K := K)
  let last := fun v : Fin m => polesTargetLast2329 n m v.val (K := K)
  obtain ⟨b,hb,hz⟩ := poles_common_original_extra ℓ last
  let z (v : Fin m) : Fin 3 → K := polesFirstSix.mulVec b + last v
  let B (u : Fin n) (t : Fin 3) (i : Fin 2) : K :=
    b (polesBankCoord2329 t i) - ℓ u (polesBankCoord2329 t i)
  have hB (u t i) : B u t i ≠ 0 := hb u (polesBankCoord2329 t i)
  obtain ⟨d,hd,hhit,hoff,hon⟩ := poles_simultaneous_literal_hit_guards hm B hB z hz
  refine ⟨b,d,hd,?_⟩
  intro beta extra hEq hSing hExtra hRes
  exact poles_original_hit_conormal_zero hm hextra beta extra
    (fun _ t i => polesPlaneFrame t i) (fun u _ t i => B u t i)
    (fun u v t i => polesPhysicalCoefficient n m u.val v.val t i)
    (fun u _ t i => d u t i) (fun u v _ => polesPhysicalH n m u.val v.val)
    (fun _ v _ => z v) (fun _ v _ => z v) z
    (fun u v _ hhit0 => poles_physical_hit_readback hhit0)
    (fun u _ t i => hd u t i) hEq hSing hExtra hhit hoff
    (fun _ v t _ => hon v t) (fun _ _ _ => rfl) hRes

#print axioms poles_original_h_readback2329
#print axioms poles_literal_columns2329
#print axioms poles_conormal_zero_at_literal_hit_placement2329
end RectangularH3.FiveCorePoles
