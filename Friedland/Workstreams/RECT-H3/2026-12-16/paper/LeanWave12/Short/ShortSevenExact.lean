import ShortSevenArithmetic

namespace RectangularH3.ShortPlateau

def goodSeedSeven (u e t : ℕ) : Prop :=
  0<u ∧ (e=7 ∨ e=8) ∧ t ≤ expected 7 e (e+u) ∧ 0<slope 7 e u t ∧
    expected 7 (exactStart 7 u e t) (exactStart 7 u e t+u) =
      t+7*firstTick (7*D 7 u*J 7 u) (2*e+J 7 u) (slope 7 e u t).toNat

instance (u e t : ℕ) : Decidable (goodSeedSeven u e t) := by unfold goodSeedSeven; infer_instance

theorem seed_seven_attained :
    ∀ i : Fin seedSevenList.length, ∃ (e : Fin 9) (t : Fin 28),
        goodSeedSeven (seedSevenList.get i).2 e t ∧
        exactStart 7 (seedSevenList.get i).2 e t = (seedSevenList.get i).1 := by decide +kernel

theorem seed_seven_exact_outside_small {b u : ℕ} (hu : 0<u) (hg : u+2<7) (hb : 8<b) :
    (b,u)∈seedSevenList ↔ ∃ e t, goodSeedSeven u e t ∧ exactStart 7 u e t=b := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
    obtain ⟨e,t,het,hb⟩ := seed_seven_attained i
    rw [hi] at het hb
    exact ⟨e,t,het,hb⟩
  · rintro ⟨e,t,hg',hr⟩
    obtain ⟨_,he,ht,hs,hc⟩ := hg'
    have hout := seed_seven_bound hu hg he ht hs hc
    rw [hr] at hout
    exact hout.resolve_left (by omega)

#print axioms seed_seven_exact_outside_small
end RectangularH3.ShortPlateau
