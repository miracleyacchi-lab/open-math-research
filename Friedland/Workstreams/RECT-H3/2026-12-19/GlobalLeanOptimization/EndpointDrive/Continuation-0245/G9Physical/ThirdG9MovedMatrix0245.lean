import ThirdG9MovedRadial0245

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial
open scoped BigOperators

def g9AxisBase0245 {c r : ℕ} (group : Fin r → Fin c) : Fin r → Fin c → ℂ :=
  fun t => Pi.single (group t) 1

/-- Only two divided radial columns are adjoined to the exact existing
weighted zero matrix per moved bridge label. -/
def g9MovedExtra0245 {a b c r : ℕ} {B : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (group : Fin r → Fin c)
    (moves : B → G9MovedBridge0245 a b r) : Matrix (TensorIndex a b c) (B × Bool) ℂ :=
  fun u q =>
    let s := moves q.1
    if q.2 then x s.label u.1 * s.dy u.2.1 * (g9AxisBase0245 group s.rightOwner u.2.2)
    else s.dx u.1 * y s.label u.2.1 * (g9AxisBase0245 group s.leftOwner u.2.2)

def g9MovedZero0245 {a b c r : ℕ} {S B : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (group : Fin r → Fin c)
    (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (moves : B → G9MovedBridge0245 a b r) :
    Matrix (TensorIndex a b c) ((ArmIndex a b c r ⊕ S) ⊕ (B × Bool)) ℂ :=
  fun u q => q.elim (g9PhysicalZeroMatrix2342 x y _ extra order picks u) (g9MovedExtra0245 x y group moves u)

def g9MovedPoly0245 {a b c r : ℕ} {S B : Type*}
    (X : Fin r → Fin a → MvPolynomial Unit ℂ)
    (Y : Fin r → Fin b → MvPolynomial Unit ℂ) (group : Fin r → Fin c)
    (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (moves : B → G9MovedBridge0245 a b r) :
    Matrix (TensorIndex a b c) ((ArmIndex a b c r ⊕ S) ⊕ (B × Bool))
      (MvPolynomial Unit ℂ) :=
  fun u q => q.elim
    (fun q => q.elim (tangentMatrix X Y (fun t i => C (g9AxisBase0245 group t i)) u)
      (fun q => let p := picks q
       (if p.reverse then X p.later u.1 * Y p.earlier u.2.1 else
         X p.earlier u.1 * Y p.later u.2.1) * C (extra p.earlier u.2.2)))
    (fun q => let s := moves q.1
      if q.2 then X s.label u.1 * C (s.dy u.2.1) * C (g9AxisBase0245 group s.rightOwner u.2.2)
      else C (s.dx u.1) * Y s.label u.2.1 * C (g9AxisBase0245 group s.leftOwner u.2.2))

theorem g9_moved_poly_eval0245 {a b c r : ℕ} {S B : Type*}
    (X : Fin r → Fin a → MvPolynomial Unit ℂ)
    (Y : Fin r → Fin b → MvPolynomial Unit ℂ) (group : Fin r → Fin c)
    (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (moves : B → G9MovedBridge0245 a b r) (z : Unit → ℂ) :
    (g9MovedPoly0245 X Y group extra order picks moves).map (eval z) =
      g9MovedZero0245 (fun t i => eval z (X t i)) (fun t j => eval z (Y t j))
        group extra order picks moves := by
  ext u q
  rcases q with (q|q)|⟨b,e⟩
  · change ((tangentMatrix X Y (fun t i => C (g9AxisBase0245 group t i))).map (eval z)) u q = _
    rw [tangentMatrix_map]
    simp [g9MovedZero0245,g9PhysicalZeroMatrix2342]
  · by_cases hh : (picks q).reverse = true <;>
      simp [g9MovedPoly0245,g9MovedZero0245,g9PhysicalZeroMatrix2342,g9WeightedFactor2342,hh]
  · cases e <;> simp [g9MovedPoly0245,g9MovedZero0245,g9MovedExtra0245]

#print axioms g9_moved_poly_eval0245
end
end RectangularH3.ThirdG9
