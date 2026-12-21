import D8PhysicalPools2018

namespace RectangularH3.D8Representative
open Gale

def d8LocalPrivate2232 (q : Fin 8) : Fin 6 ⊕ Unit ↪ Fin 15 where
  toFun j := d8Slots2018 (.inr (q,j))
  inj' := by
    intro a b e
    have ev := congrArg Fin.val e
    rcases a with a|a <;> rcases b with b|b
    · change a.val + 1 = b.val + 1 at ev
      exact congrArg Sum.inl (Fin.ext (by omega))
    · change a.val + 1 = q.val + 7 at ev
      have := a.isLt
      omega
    · change q.val + 7 = b.val + 1 at ev
      have := b.isLt
      omega
    · cases a
      cases b
      rfl

theorem d8LocalPrivate_ne_zero2232 (q : Fin 8) (j : Fin 6 ⊕ Unit) :
    (d8LocalPrivate2232 q j).val ≠ 0 := by
  rcases j with j|j
  · change j.val+1 ≠ 0
    omega
  · change q.val+7 ≠ 0
    omega

theorem d8PoolPrivate_ne_shared2232 (s : Fin 8) (j : Fin 15) (h : j.val ≠ 0) :
    d8Pool2018 s j ≠ 436 := by
  intro e
  apply h
  exact congrArg Fin.val ((d8Pool2018 s).injective (e.trans (d8Pool_shared2018 s).symm))

def d8Selected2232 (pick : Fin 8 → Fin 8) : LinkedIndex1920 ↪ Fin 437 where
  toFun
    | .inl _ => 436
    | .inr (t,j) => d8Pool2018 t (d8LocalPrivate2232 (pick t) j)
  inj' := by
    intro a b h
    rcases a with a|⟨s,i⟩ <;> rcases b with b|⟨t,j⟩
    · cases a
      cases b
      rfl
    · exact (d8PoolPrivate_ne_shared2232 t _ (d8LocalPrivate_ne_zero2232 _ j) h.symm).elim
    · exact (d8PoolPrivate_ne_shared2232 s _ (d8LocalPrivate_ne_zero2232 _ i) h).elim
    · by_cases e : s = t
      · subst t
        have hij := (d8LocalPrivate2232 (pick s)).injective ((d8Pool2018 s).injective h)
        subst j
        rfl
      · exact (d8Pool_private_disjoint2018 s t e _ _
          (d8LocalPrivate_ne_zero2232 _ i) (d8LocalPrivate_ne_zero2232 _ j) h).elim

#print axioms d8Selected2232
end RectangularH3.D8Representative
