import ShortDirectSeeds
namespace RectangularH3.ShortPlateau

def exactStart (a u e t : ℕ) :=
  e+2*firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat

theorem small_seed5_enum :
    ∀ (u : Fin 3) (e : Fin 7) (t : Fin 16), 0<u.val → (e.val=5 ∨ e.val=6) →
      t.val ≤ expected 5 e.val (e.val+u.val) → 0<slope 5 e.val u.val t.val →
      expected 5 (exactStart 5 u.val e.val t.val) (exactStart 5 u.val e.val t.val+u.val) =
        t.val+5*firstTick (5*D 5 u.val*J 5 u.val) (2*e.val+J 5 u.val)
          (slope 5 e.val u.val t.val).toNat →
      exactStart 5 u.val e.val t.val ≤ 8 ∨
        (exactStart 5 u.val e.val t.val=10 ∧ u.val=2) := by decide +kernel

theorem small_seed6_enum :
    ∀ (u : Fin 4) (e : Fin 8) (t : Fin 21), 0<u.val → (e.val=6 ∨ e.val=7) →
      t.val ≤ expected 6 e.val (e.val+u.val) → 0<slope 6 e.val u.val t.val →
      expected 6 (exactStart 6 u.val e.val t.val) (exactStart 6 u.val e.val t.val+u.val) =
        t.val+6*firstTick (6*D 6 u.val*J 6 u.val) (2*e.val+J 6 u.val)
          (slope 6 e.val u.val t.val).toNat →
      exactStart 6 u.val e.val t.val ≤ 8 ∨
        ((exactStart 6 u.val e.val t.val=20 ∨ exactStart 6 u.val e.val t.val=21) ∧ u.val=1) := by decide +kernel

theorem exactStart_ge {a u e t : ℕ} (h : a≤e) : a≤exactStart a u e t := by
  unfold exactStart
  omega

theorem small_seed5_bound {u e t : ℕ} (hu : 0<u) (hgap : u+2<5)
    (he : e=5 ∨ e=6) (ht : t≤expected 5 e (e+u)) (hs : 0<slope 5 e u t)
    (hcritical : expected 5 (exactStart 5 u e t) (exactStart 5 u e t+u) =
      t+5*firstTick (5*D 5 u*J 5 u) (2*e+J 5 u) (slope 5 e u t).toNat) :
    exactStart 5 u e t ≤ 8 ∨ (exactStart 5 u e t=10 ∧ u=2) := by
  have hR : expected 5 e (e+u) ≤ 15 := by
    rcases (show u=1 ∨ u=2 by omega) with rfl|rfl <;> rcases he with rfl|rfl <;> decide
  exact small_seed5_enum ⟨u,by omega⟩ ⟨e,by omega⟩ ⟨t,by omega⟩ hu he ht hs hcritical

theorem small_seed6_bound {u e t : ℕ} (hu : 0<u) (hgap : u+2<6)
    (he : e=6 ∨ e=7) (ht : t≤expected 6 e (e+u)) (hs : 0<slope 6 e u t)
    (hcritical : expected 6 (exactStart 6 u e t) (exactStart 6 u e t+u) =
      t+6*firstTick (6*D 6 u*J 6 u) (2*e+J 6 u) (slope 6 e u t).toNat) :
    exactStart 6 u e t ≤ 8 ∨ ((exactStart 6 u e t=20 ∨ exactStart 6 u e t=21) ∧ u=1) := by
  have hR : expected 6 e (e+u) ≤ 20 := by
    rcases (show u=1 ∨ u=2 ∨ u=3 by omega) with rfl|rfl|rfl <;> rcases he with rfl|rfl <;> decide
  exact small_seed6_enum ⟨u,by omega⟩ ⟨e,by omega⟩ ⟨t,by omega⟩ hu he ht hs hcritical
#print axioms small_seed5_bound
#print axioms small_seed6_bound
end RectangularH3.ShortPlateau
