import SmallSeedArithmetic

namespace RectangularH3.ShortPlateau

/-- The direct critical first widths for a=7 beyond the already checked b≤8,
represented as pairs (second axis, third-axis gap). -/
def seedSevenList : List (ℕ × ℕ) :=
  [(11,1),(11,3),(12,2),(18,1),(21,2),(24,3),(27,4),(39,1),(70,2)]

theorem seed_seven_enum :
    ∀ (u : Fin 5) (e : Fin 9) (t : Fin 28), 0<u.val → (e.val=7 ∨ e.val=8) →
      t.val ≤ expected 7 e.val (e.val+u.val) → 0<slope 7 e.val u.val t.val →
      expected 7 (exactStart 7 u.val e.val t.val) (exactStart 7 u.val e.val t.val+u.val) =
        t.val+7*firstTick (7*D 7 u.val*J 7 u.val) (2*e.val+J 7 u.val)
          (slope 7 e.val u.val t.val).toNat →
      exactStart 7 u.val e.val t.val ≤ 8 ∨
        (exactStart 7 u.val e.val t.val, u.val)∈seedSevenList := by decide +kernel

theorem seed_seven_bound {u e t : ℕ} (hu : 0<u) (hgap : u+2<7)
    (he : e=7 ∨ e=8) (ht : t≤expected 7 e (e+u)) (hs : 0<slope 7 e u t)
    (hcritical : expected 7 (exactStart 7 u e t) (exactStart 7 u e t+u) =
      t+7*firstTick (7*D 7 u*J 7 u) (2*e+J 7 u) (slope 7 e u t).toNat) :
    exactStart 7 u e t ≤ 8 ∨ (exactStart 7 u e t, u)∈seedSevenList := by
  have hR : expected 7 e (e+u) ≤ 27 := by
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 by omega) with rfl|rfl|rfl|rfl <;>
      rcases he with rfl|rfl <;> decide
  exact seed_seven_enum ⟨u,by omega⟩ ⟨e,by omega⟩ ⟨t,by omega⟩ hu he ht hs hcritical

#print axioms seed_seven_bound

end RectangularH3.ShortPlateau
