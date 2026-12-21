import ThirdG9PhysicalGridTransport

namespace RectangularH3.ThirdG9
noncomputable section
open scoped BigOperators
open Matrix MvPolynomial

/-- A literal normalized column uses two original arms with the same
differentiated coordinate. Its other first/second coordinate and its
unperturbed third vector coincide on these two marks. -/
structure G9LiteralStarPick {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base : Fin r → Fin c → ℂ) (order : Fin r → ℕ) where
  earlier : Fin r
  later : Fin r
  axis : Fin a ⊕ Fin b
  precedes : order earlier < order later
  sameBase : base earlier = base later
  sameOpposite : match axis with
    | .inl _ => y earlier = y later
    | .inr _ => x earlier = x later

def g9PickArm {a b c r : ℕ} (t : Fin r) (q : Fin a ⊕ Fin b) : ArmIndex a b c r :=
  (t, q.elim Sum.inl (fun j => .inr (.inl j)))

def g9ThirdPath {c r : ℕ} (base extra : Fin r → Fin c → ℂ)
    (order : Fin r → ℕ) (e : ℂ) (t : Fin r) (k : Fin c) : ℂ :=
  base t k + e^(order t+1)*extra t k

def g9ThirdPathPoly {c r : ℕ} (base extra : Fin r → Fin c → ℂ)
    (order : Fin r → ℕ) (t : Fin r) (k : Fin c) : MvPolynomial Unit ℂ :=
  C (base t k) + X ()^(order t+1)*C (extra t k)

def g9PickEntry {a b c r : ℕ}
    {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (extra : Fin r → Fin c → ℂ) (s : G9LiteralStarPick x y base order)
    (u : TensorIndex a b c) : MvPolynomial Unit ℂ :=
  C (match s.axis with
     | .inl h => if h=u.1 then y s.earlier u.2.1 else 0
     | .inr h => if h=u.2.1 then x s.earlier u.1 else 0) *
    (C (extra s.earlier u.2.2) -
      X ()^(order s.later-order s.earlier)*C (extra s.later u.2.2))

/-- The value of a physical normalized column at the special fibre is
exactly the selected earlier star with its literal tensor-arm factor. -/
theorem g9_pick_entry_at_zero {a b c r : ℕ}
    {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (extra : Fin r → Fin c → ℂ) (s : G9LiteralStarPick x y base order)
    (u : TensorIndex a b c) :
    eval (fun _ => (0 : ℂ)) (g9PickEntry extra s u) =
      (match s.axis with
       | .inl h => if h=u.1 then y s.earlier u.2.1 else 0
       | .inr h => if h=u.2.1 then x s.earlier u.1 else 0) * extra s.earlier u.2.2 := by
  have hp : order s.later-order s.earlier ≠ 0 := by have h := s.precedes; omega
  simp [g9PickEntry, zero_pow hp]

/-- Factor one normalized column by the actual pair of old tensor arms.
This checks both first- and second-axis cases before any rank test. -/
theorem g9_pick_entry_mul_power {a b c r : ℕ}
    {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (extra : Fin r → Fin c → ℂ) (s : G9LiteralStarPick x y base order)
    (e : ℂ) (u : TensorIndex a b c) :
    eval (fun _ => e) (g9PickEntry extra s u) * e^(order s.earlier+1) =
      tangentMatrix x y (g9ThirdPath base extra order e) u (g9PickArm s.earlier s.axis) -
      tangentMatrix x y (g9ThirdPath base extra order e) u (g9PickArm s.later s.axis) := by
  rcases u with ⟨i,j,k⟩
  have hbase := congrFun s.sameBase k
  have hs := s.precedes
  have hp : e^(order s.later+1) = e^(order s.earlier+1)*e^(order s.later-order s.earlier) := by
    rw [← pow_add, show order s.earlier+1+(order s.later-order s.earlier)=order s.later+1 by omega]
  rcases hq : s.axis with h|h
  · have ho : y s.earlier = y s.later := by simpa only [hq] using s.sameOpposite
    have hyv := congrFun ho j
    by_cases hu : h=i
    · simp [g9PickEntry, hq, g9PickArm, tangentMatrix, g9ThirdPath, hu, hbase, hyv, hp]; ring
    · simp [g9PickEntry, hq, g9PickArm, tangentMatrix, hu]
  · have ho : x s.earlier = x s.later := by simpa only [hq] using s.sameOpposite
    have hxv := congrFun ho i
    by_cases hu : h=j
    · simp [g9PickEntry, hq, g9PickArm, tangentMatrix, g9ThirdPath, hu, hbase, hxv, hp]; ring
    · simp [g9PickEntry, hq, g9PickArm, tangentMatrix, hu]

def g9LiteralStarMatrix {a b c r : ℕ} {S : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9LiteralStarPick x y base order) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ S) (MvPolynomial Unit ℂ) :=
  fun u q => q.elim
    (fun q => tangentMatrix (fun t i => C (x t i)) (fun t j => C (y t j))
      (g9ThirdPathPoly base extra order) u q)
    (fun q => g9PickEntry extra (picks q) u)

/-- Genuine transport for this same pointed configuration. The only
remaining certificate is surjectivity at the special fibre; there is
no hypothesis asserting the added columns are old-arm combinations. -/
theorem grid_of_g9_literal_star_matrix {a b c r : ℕ} {S : Type*} [Fintype S]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9LiteralStarPick x y base order)
    (hzero : Function.Surjective
      ((g9LiteralStarMatrix x y base extra order picks).map (eval (fun _ => 0))).mulVec) :
    GridSpan a b c r := by
  classical
  apply grid_of_literal_star_specialization_next x y (g9ThirdPath base extra order)
    (g9LiteralStarMatrix x y base extra order picks) hzero
  intro e he
  let U := tangentMatrix x y (g9ThirdPath base extra order e)
  let sing (q : ArmIndex a b c r) (z : ℂ) : ArmIndex a b c r → ℂ := Pi.single q z
  let D : Matrix (ArmIndex a b c r) (ArmIndex a b c r ⊕ S) ℂ := fun p q =>
    q.elim (fun q => sing q 1 p) fun q =>
      let s := picks q
      let z := (e^(order s.earlier+1))⁻¹
      sing (g9PickArm s.earlier s.axis) z p -
        sing (g9PickArm s.later s.axis) z p
  refine ⟨D,?_⟩
  ext u q
  cases q with
  | inl q =>
    change ((tangentMatrix (fun t i => C (x t i)) (fun t j => C (y t j))
      (g9ThirdPathPoly base extra order)).map (eval (fun _ => e))) u q =
      U.mulVec (Pi.single q 1) u
    rw [tangentMatrix_map, Matrix.mulVec_single_one]
    simp [U, g9ThirdPathPoly, Matrix.col_apply]; rfl
  | inr q =>
    let s := picks q
    let p := e^(order s.earlier+1)
    let l := g9PickArm (c:=c) s.earlier s.axis
    let h := g9PickArm (c:=c) s.later s.axis
    change eval (fun _ => e) (g9PickEntry extra s u) =
      U.mulVec (Pi.single l p⁻¹ - Pi.single h p⁻¹) u
    have hmul := g9_pick_entry_mul_power extra s e u
    change eval (fun _ => e) (g9PickEntry extra s u) * p = U u l - U u h at hmul
    have hp : p ≠ 0 := pow_ne_zero _ he
    calc
      _ = (eval (fun _ => e) (g9PickEntry extra s u) * p) * p⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
      _ = _ := by
        rw [hmul, Matrix.mulVec_sub]
        change (U u l - U u h) * p⁻¹ =
          dotProduct (U u) (Pi.single l p⁻¹) - dotProduct (U u) (Pi.single h p⁻¹)
        rw [dotProduct_single, dotProduct_single, sub_mul]

#print axioms g9_pick_entry_at_zero
#print axioms g9_pick_entry_mul_power
#print axioms grid_of_g9_literal_star_matrix
end
end RectangularH3.ThirdG9
