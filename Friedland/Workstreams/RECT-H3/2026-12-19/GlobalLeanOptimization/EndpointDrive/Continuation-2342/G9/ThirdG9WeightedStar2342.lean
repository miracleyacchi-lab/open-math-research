import ThirdG9LiteralStarMatrix1104

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial
open scoped BigOperators

/-- One oriented G9 crossing on two original owner labels. Equal third
base is required but no equality of the donors' raw first/second factors
is imposed. The added column is a difference of weighted actual arms. -/
structure G9WeightedPick2342 {c r : ℕ} (base : Fin r → Fin c → ℂ)
    (order : Fin r → ℕ) where
  earlier : Fin r
  later : Fin r
  precedes : order earlier < order later
  sameBase : base earlier = base later
  reverse : Bool

def g9WeightedFactor2342 {a b c r : ℕ} {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : G9WeightedPick2342 base order) (i : Fin a) (j : Fin b) : ℂ :=
  if s.reverse then x s.later i * y s.earlier j else x s.earlier i * y s.later j

def g9WeightedCoeff2342 {a b c r : ℕ} {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : G9WeightedPick2342 base order) (q : ArmIndex a b c r) : ℂ :=
  q.2.elim
    (fun i => if s.reverse then (if q.1 = s.earlier then x s.later i else 0)
      else (if q.1 = s.later then -x s.earlier i else 0))
    (Sum.elim (fun j => if s.reverse then (if q.1 = s.later then -y s.earlier j else 0)
      else (if q.1 = s.earlier then y s.later j else 0)) (fun _ => 0))

/-- This physical plane contrast uses original derivatives with
coefficients X_i/Y_j, so all raw donor labels remain independent. -/
theorem g9_weighted_arm_contrast2342 {a b c r : ℕ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (s : G9WeightedPick2342 base order)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    (tangentMatrix x y z).mulVec (g9WeightedCoeff2342 x y s) (i,j,k) =
      g9WeightedFactor2342 x y s i j * (z s.earlier k-z s.later k) := by
  rw [tangentMatrix_action]
  by_cases h : s.reverse = true
  · simp [g9WeightedCoeff2342,g9WeightedFactor2342,h, Finset.sum_add_distrib, ite_mul, mul_ite]
    ring
  · have hh : s.reverse = false := Bool.eq_false_of_not_eq_true h
    simp [g9WeightedCoeff2342,g9WeightedFactor2342,hh, Finset.sum_add_distrib, ite_mul, mul_ite]
    ring

def g9WeightedEntry2342 {a b c r : ℕ} {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (extra : Fin r → Fin c → ℂ) (p : G9WeightedPick2342 base order)
    (u : TensorIndex a b c) : MvPolynomial Unit ℂ :=
  C (g9WeightedFactor2342 x y p u.1 u.2.1) *
    (C (extra p.earlier u.2.2) -
      X ()^(order p.later-order p.earlier)*C (extra p.later u.2.2))

theorem g9_weighted_entry_zero2342 {a b c r : ℕ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (extra : Fin r → Fin c → ℂ) (p : G9WeightedPick2342 base order)
    (u : TensorIndex a b c) :
    eval (fun _ => (0 : ℂ)) (g9WeightedEntry2342 x y extra p u) =
      g9WeightedFactor2342 x y p u.1 u.2.1 * extra p.earlier u.2.2 := by
  have hh : order p.later-order p.earlier ≠ 0 := by have hg := p.precedes; omega
  simp [g9WeightedEntry2342,zero_pow hh]

theorem g9_weighted_entry_mul_power2342 {a b c r : ℕ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (extra : Fin r → Fin c → ℂ) (p : G9WeightedPick2342 base order)
    (e : ℂ) (u : TensorIndex a b c) :
    eval (fun _ => e) (g9WeightedEntry2342 x y extra p u) * e^(order p.earlier+1) =
      (tangentMatrix x y (g9ThirdPath base extra order e)).mulVec (g9WeightedCoeff2342 x y p) u := by
  rcases u with ⟨i,j,k⟩
  rw [g9_weighted_arm_contrast2342]
  have he : e^(order p.later+1) = e^(order p.earlier+1) * e^(order p.later-order p.earlier) := by
    rw [← pow_add,show order p.earlier+1+(order p.later-order p.earlier)=order p.later+1 by
      have hh := p.precedes; omega]
  simp only [g9WeightedEntry2342,map_mul,map_sub,map_pow,eval_C,eval_X,g9ThirdPath,
    congrFun p.sameBase k,he]
  ring

#print axioms g9_weighted_arm_contrast2342
#print axioms g9_weighted_entry_mul_power2342
end
end RectangularH3.ThirdG9
