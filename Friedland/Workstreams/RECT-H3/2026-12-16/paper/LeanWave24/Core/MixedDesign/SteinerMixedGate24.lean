import SteinerMixedPowers24
import SteinerFanoGate23

namespace RectangularH3.ShortPencil.Steiner

def mixedExponentPairs (cap : ℕ) : List (ℕ × ℕ) :=
  (List.range (Nat.log 7 cap+1)).flatMap fun i =>
    (List.range (Nat.log 13 cap+1)).map fun j => (i,j)

def mixedChoices (cap : ℕ) : List ℕ :=
  ((mixedExponentPairs cap).filter fun u => decide (0 < u.1+u.2)).map
    fun u => mixedS u.1 u.2

theorem mixed_choices_sound (cap : ℕ) : CatalogSound (mixedChoices cap) := by
  intro s hs
  obtain ⟨⟨i,j⟩,hpair,rfl⟩ := List.mem_map.mp hs
  have hp : 0 < i+j := of_decide_eq_true (List.mem_filter.mp hpair).2
  exact ⟨mixed_pos hp,mixed_design i j⟩

theorem mixed_choices_complete {cap i j : ℕ} (hp : 0 < i+j) (H : mixedHead i j ≤ cap) :
    mixedS i j∈mixedChoices cap := by
  have hi : 7^i ≤ cap := by
    apply le_trans _ H
    exact (Nat.mul_one (7^i)).symm.trans_le <|
      Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))
  have hj : 13^j ≤ cap := by
    apply le_trans _ H
    exact (Nat.one_mul (13^j)).symm.trans_le <|
      Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))
  have hli := Nat.le_log_of_pow_le (by decide : 1 < 7) hi
  have hlj := Nat.le_log_of_pow_le (by decide : 1 < 13) hj
  apply List.mem_map.mpr
  refine ⟨(i,j),List.mem_filter.mpr ⟨?_,decide_eq_true hp⟩,rfl⟩
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩

/-- The search domain grows logarithmically in each exponent with the
head capacity. It is not a fixed list of dimensions or geometric tests. -/
def MixedGate (a b c r : ℕ) : Prop :=
  0 < c ∧ CatalogOrientation (mixedChoices (fanoCap a b c r)) a b c r

instance (a b c r : ℕ) : Decidable (MixedGate a b c r) := by
  unfold MixedGate CatalogOrientation
  infer_instance

def MixedCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  MixedGate a b c r ∨ MixedGate a c b r ∨ MixedGate b c a r

instance (a b c : ℕ) : Decidable (MixedCertified a b c) := by unfold MixedCertified; infer_instance

theorem mixed_gate_complete {a b c r : ℕ} :
    MixedGate a b c r ↔ 0 < c ∧ ∃ i j, 0 < i+j ∧ CatalogGate (mixedS i j) a b c r := by
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp h
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp hs
    exact ⟨hc,i,j,of_decide_eq_true (List.mem_filter.mp hp).2,of_decide_eq_true hh⟩
  · rintro ⟨hc,i,j,hp,h⟩
    refine ⟨hc,List.any_eq_true.mpr ⟨mixedS i j,mixed_choices_complete hp ?_,decide_eq_true h⟩⟩
    obtain ⟨ha,hb,hmark,_⟩ := h
    have hn : 0 < catalogSlices c := by unfold catalogSlices; omega
    have he : catalogHead (mixedS i j)=mixedHead i j := mixed_order i j
    rw [he] at ha hb hmark
    exact le_min ha (le_min hb ((Nat.le_div_iff_mul_le hn).2 (by rwa [Nat.mul_comm])))

theorem mixed_grid_gate {a b c r : ℕ} (h : MixedGate a b c r) : GridSpan a b c r :=
  catalog_orientation_grid (mixed_choices_sound _) h.2

theorem mixed_certified_grid {a b c : ℕ} (h : MixedCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact mixed_grid_gate h
  · exact Boundary.Matching.swap_last (mixed_grid_gate h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (mixed_grid_gate h))

#print axioms mixed_gate_complete
#print axioms mixed_certified_grid
end RectangularH3.ShortPencil.Steiner
