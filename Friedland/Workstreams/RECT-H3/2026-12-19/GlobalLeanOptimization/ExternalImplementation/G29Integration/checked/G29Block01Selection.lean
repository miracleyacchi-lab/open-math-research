import G29Block01DataAudit
import Mathlib.Data.List.Nodup

namespace RectangularH3.External.G29
set_option maxRecDepth 12000

private theorem gap_between_runs :
    selectedRuns01.Pairwise (fun a b => a.2 < b.1 ∨ b.2 < a.1) := by
  decide +kernel

theorem selectedCols01_nodup : selectedCols01.Nodup := by
  unfold selectedCols01
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact List.nodup_range.map (by intro i j hij; exact Nat.add_left_cancel hij)
  · apply List.Pairwise.imp ?_ gap_between_runs
    intro a b hab k hk₀ hk₁
    obtain ⟨i, hi, h₀⟩ := List.mem_map.mp hk₀
    obtain ⟨j, hj, h₁⟩ := List.mem_map.mp hk₁
    have il := List.mem_range.mp hi
    have jl := List.mem_range.mp hj
    rcases a with ⟨a₀,a₁⟩
    rcases b with ⟨b₀,b₁⟩
    change a₁ < b₀ ∨ b₁ < a₀ at hab
    change a₀+i=k at h₀
    change b₀+j=k at h₁
    change i < a₁+1-a₀ at il
    change j < b₁+1-b₀ at jl
    omega

theorem selectedCol01_injective : Function.Injective selectedCol01 := by
  intro a b h
  apply Fin.ext
  have ha : a.val < selectedCols01.length := by simpa only [selectedCols01_size] using a.isLt
  have hb : b.val < selectedCols01.length := by simpa only [selectedCols01_size] using b.isLt
  have hh : selectedCols01[a.val]'ha = selectedCols01[b.val]'hb :=
    congrArg Fin.val h
  exact (selectedCols01_nodup.getElem_inj_iff).mp hh

#print axioms selectedCol01_injective
end RectangularH3.External.G29
