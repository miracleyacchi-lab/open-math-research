import Std

namespace Erdos1052.OddPacket

theorem sum_even (xs : List Int) (h : ∀ x ∈ xs, 2 ∣ x) :
    2 ∣ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := ih (fun z hz => h z (by simp [hz]))
    refine ⟨a+b, ?_⟩
    simp only [List.sum_cons]
    omega

/-- Neither an isolated odd summand nor a block containing exactly one of
the two distinguished odd terms can vanish with its other terms even. -/
theorem odd_not_cancelled (d : Int) (xs : List Int)
    (odd : ¬ 2 ∣ d) (rest : ∀ x ∈ xs, 2 ∣ x) : d + xs.sum ≠ 0 := by
  obtain ⟨b,hb⟩ := sum_even xs rest
  intro h
  exact odd ⟨-b, by omega⟩

/-- Every odd denominator from a nonempty affine-repeat program remains a
2-adic unit after selecting any subset of even multipliers to set to zero. -/
theorem geom_den_odd (m : Int) (hm : 2 ∣ m) : ¬ 2 ∣ m - 1 := by
  obtain ⟨a,ha⟩ := hm
  rintro ⟨b,hb⟩
  omega

#print axioms sum_even
#print axioms odd_not_cancelled
#print axioms geom_den_odd

end Erdos1052.OddPacket
