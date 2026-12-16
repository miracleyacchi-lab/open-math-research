import SmallSeedArithmetic
namespace RectangularH3.ShortPlateau

def seedEightList : List (ℕ × ℕ) :=
  [(10,1),(10,3),(12,2),(13,2),(14,1),(15,1),(15,4),(16,4),
    (23,3),(24,3),(28,2),(29,2),(32,1),(33,1)]

theorem seed_eight_enum :
    ∀ (u : Fin 6) (e : Fin 10) (t : Fin 36), 0<u.val → (e.val=8 ∨ e.val=9) →
      t.val ≤ expected 8 e.val (e.val+u.val) → 0<slope 8 e.val u.val t.val →
      expected 8 (exactStart 8 u.val e.val t.val) (exactStart 8 u.val e.val t.val+u.val) =
        t.val+8*firstTick (8*D 8 u.val*J 8 u.val) (2*e.val+J 8 u.val)
          (slope 8 e.val u.val t.val).toNat →
      exactStart 8 u.val e.val t.val ≤ 9 ∨
        (exactStart 8 u.val e.val t.val, u.val)∈seedEightList := by decide +kernel

theorem seed_eight_bound {u e t : ℕ} (hu : 0<u) (hgap : u+2<8)
    (he : e=8 ∨ e=9) (ht : t≤expected 8 e (e+u)) (hs : 0<slope 8 e u t)
    (hcritical : expected 8 (exactStart 8 u e t) (exactStart 8 u e t+u) =
      t+8*firstTick (8*D 8 u*J 8 u) (2*e+J 8 u) (slope 8 e u t).toNat) :
    exactStart 8 u e t ≤ 9 ∨ (exactStart 8 u e t, u)∈seedEightList := by
  have hR : expected 8 e (e+u) ≤ 35 := by
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      rcases he with rfl|rfl <;> decide
  exact seed_eight_enum ⟨u,by omega⟩ ⟨e,by omega⟩ ⟨t,by omega⟩ hu he ht hs hcritical

#print axioms seed_eight_bound
end RectangularH3.ShortPlateau
