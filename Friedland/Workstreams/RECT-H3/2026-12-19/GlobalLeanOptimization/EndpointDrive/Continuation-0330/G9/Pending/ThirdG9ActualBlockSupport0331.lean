import ThirdG9ActualG2PhysicalRows0245

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix
open scoped BigOperators

/-- Test support on the original physical columns, not on a projected
array with unconstrained rows deleted. For cross picks the support is
the one actual extra direction on the earlier original label. -/
def g9InsideOriginalColumn0331 {a b c r : ℕ} {S : Type*}
    (group : Fin r → Fin c) (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (D : Finset (Fin c)) : ArmIndex a b c r ⊕ S → Prop
  | .inl (i, .inl _) => group i ∈ D
  | .inl (i, .inr (.inl _)) => group i ∈ D
  | .inl (_, .inr (.inr k)) => k ∈ D
  | .inr s => ∀ k, k ∉ D → extra (picks s).earlier k = 0

/-- Literal support of each selected column in the true G9 zero
matrix. In particular, a coupled pick is admissible on a pair (or
larger block), not on one single slice. -/
theorem g9_actual_column_outside_zero0331 {a b c r : ℕ} {S : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (group : Fin r → Fin c) (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (D : Finset (Fin c)) (u : TensorIndex a b c) (hu : u.2.2 ∉ D)
    (q : ArmIndex a b c r ⊕ S)
    (hq : g9InsideOriginalColumn0331 group extra order picks D q) :
    g9PhysicalZeroMatrix2342 x y _ extra order picks u q = 0 := by
  classical
  rcases q with ⟨i,e|e|k⟩|s
  · change group i ∈ D at hq
    have hne : u.2.2 ≠ group i := fun h => hu (h.symm ▸ hq)
    change (if e = u.1 then y i u.2.1 * (Pi.single (group i) 1 : Fin c → ℂ) u.2.2 else 0)=0
    simp [Pi.single_apply,ne_comm,hne]
  · change group i ∈ D at hq
    have hne : u.2.2 ≠ group i := fun h => hu (h.symm ▸ hq)
    change (if e = u.2.1 then x i u.1 * (Pi.single (group i) 1 : Fin c → ℂ) u.2.2 else 0)=0
    simp [Pi.single_apply,ne_comm,hne]
  · change k ∈ D at hq
    have hne : k ≠ u.2.2 := fun h => hu (h ▸ hq)
    change (if k = u.2.2 then x i u.1 * y i u.2.1 else 0)=0
    simp [hne]
  · change ∀ k, k ∉ D → extra (picks s).earlier k = 0 at hq
    change g9WeightedFactor2342 x y (picks s) u.1 u.2.1 * extra (picks s).earlier u.2.2 = 0
    rw [hq _ hu,mul_zero]

/-- Actual surviving column on a singleton physical receiver. -/
theorem g9_actual_single_pick_support0331 {a b c r : ℕ} {S : Type*}
    (group : Fin r → Fin c) (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (s : S) (p : Fin c)
    (h : extra (picks s).earlier = Pi.single p 1) :
    g9InsideOriginalColumn0331 (a := a) (b := b) group extra order picks {p} (.inr s) := by
  intro k hk
  have hne : k ≠ p := fun he => hk (Finset.mem_singleton.mpr he)
  rw [h]
  simp [Pi.single_apply,ne_comm,hne]

/-- Actual surviving coupled column on its literal pair of receivers. -/
theorem g9_actual_pair_pick_support0331 {a b c r : ℕ} {S : Type*}
    (group : Fin r → Fin c) (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (s : S) (p q : Fin c)
    (h : extra (picks s).earlier = Pi.single p 1 + Pi.single q 1) :
    g9InsideOriginalColumn0331 (a := a) (b := b) group extra order picks {p,q} (.inr s) := by
  intro k hk
  have hp : k ≠ p := fun he => hk (he.symm ▸ Finset.mem_insert_self p {q})
  have hq : k ≠ q := fun he => hk (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  rw [h]
  simp [Pi.single_apply,ne_comm,hp,hq]

#print axioms g9_actual_column_outside_zero0331
#print axioms g9_actual_single_pick_support0331
#print axioms g9_actual_pair_pick_support0331
end
end RectangularH3.ThirdG9
