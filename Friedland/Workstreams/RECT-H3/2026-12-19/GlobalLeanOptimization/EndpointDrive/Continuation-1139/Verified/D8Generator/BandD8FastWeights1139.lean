import BandD8FastMark1139

namespace RectangularH3.LowDeficit.BAND
private abbrev D8 := case3aD8Input1104

private theorem sum_bound (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 375) :
    xs.sum ≤ xs.length*375 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.sum_cons,List.length_cons]
      omega

theorem case3aD8_windowOffset_le1139 (j : Nat) : D8.windowOffset j ≤ j*375 := by
  unfold EndpointInput.windowOffset
  have hh := sum_bound ((List.range j).map fun l => D8.winEnd l - D8.winStart l) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (Nat.sub_le _ _).trans (min_le_left _ _))
  simpa only [List.length_map,List.length_range] using hh

/-- Evaluates each original window coefficient by 16 binary modular
steps, including late windows and the original row-dependent weight offset. -/
theorem case3aD8_bandWeight_fast1139 (j : Fin 62) (i : Fin 375) :
    D8.bandWeight j.val i.val =
    1 + bandPmPow1139 16 (21413 + D8.windowOffset j.val +
        (i.val-D8.winStart j.val) + 1) % 1008 := by
  have hO := case3aD8_windowOffset_le1139 j.val
  have hj := j.isLt
  have hi := i.isLt
  have hs : i.val-D8.winStart j.val ≤ i.val := Nat.sub_le _ _
  have hb : 21413 + D8.windowOffset j.val + (i.val-D8.winStart j.val) + 1 < 2^16 := by
    norm_num
    omega
  change 1 + pmState 1 (21413 + D8.windowOffset j.val +
    (i.val-D8.winStart j.val) + 1) % 1008 = _
  rw [band_pmState_one_eq_fast1139 16 _ hb]

#print axioms case3aD8_bandWeight_fast1139
end RectangularH3.LowDeficit.BAND
