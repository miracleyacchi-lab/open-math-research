import LowDeficitProjection127
namespace RectangularH3.LowDeficit127
open scoped Nat
theorem longSecond_iff_plateauMax142 :
    (∀ a b c : ℕ, Strict a b c → 13 ≤ a →
      L a b + 6 < deficit a b c → deficit a b c ≤ 2*b →
        GridSpan a b c (expected a b c)) ↔
    (∀ a b e : ℕ, 13 ≤ a → a ≤ b →
      L a b + 6 < e → e ≤ 2*b →
      liveLo a b e ≤ liveHi a b e →
        GridSpan a b (liveHi a b e) (a*b-e)) := by
  have hpos : ∀ a b e : ℕ, 13 ≤ a → a ≤ b → e ≤ 2*b → 0 < a*b-e := by
    intro a b e ha hab he
    have hm : 13*b ≤ a*b := Nat.mul_le_mul_right b ha
    omega
  constructor
  · intro hall a b e ha hab hel he hu
    obtain ⟨hs, _, hE⟩ := (live_iff ha hab (by omega) (hpos a b e ha hab he)).mpr
      ⟨hu,le_rfl⟩
    have hr : expected a b (liveHi a b e) = a*b-e := by unfold deficit at hE; omega
    rw [← hr]
    exact hall a b _ hs ha (by simpa only [hE] using hel) (by simpa only [hE] using he)
  · intro hmax a b c hs ha hel he
    let e := deficit a b c
    have hR := hpos a b e ha hs.ordered₁ he
    have hg : L a b+5 ≤ c := by
      have hn := long_of_low_deficit hs ha (by omega : deficit a b c ≤ 3*b)
      have ha' := hs.ordered₁
      unfold L at *
      omega
    obtain ⟨hlo,hhi⟩ := (live_iff ha hs.ordered₁ (by omega : 0 < e) hR).mp
      ⟨hs,hg,rfl⟩
    exact concrete_grid_from_live_point ha hs.ordered₁ (by omega) hR hlo hhi
      le_rfl (hmax a b e ha hs.ordered₁ hel he (hlo.trans hhi))
#print axioms longSecond_iff_plateauMax142
end RectangularH3.LowDeficit127
