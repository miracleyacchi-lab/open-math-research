import ElevenInverseChartCalculus

namespace RectangularH3.ElevenCore

/-- Cramer numerators are determinants with one column replaced by
a constant coordinate vector. -/
noncomputable def cramerNumerator {J : Type*} [Fintype J] [DecidableEq J]
    (P : Matrix J J ℂ) (i j : J) : ℂ :=
  (fun r c => if c = i then (if r = j then 1 else 0) else P r c :
    Matrix J J ℂ).det

theorem cramer_numerator_strict
    {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [DecidableEq J]
    (P : U → Matrix J J ℂ) (x : U)
    (hp : ∀ i j, ∃ D : U →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => P y i j) D x)
    (i j : J) :
    ∃ D : U →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => cramerNumerator (P y) i j) D x := by
  unfold cramerNumerator
  apply strict_det_entries
  intro r c
  by_cases hc : c = i
  · exact ⟨0, by simpa [hc] using
      (hasStrictFDerivAt_const (x := x) (if r = j then (1 : ℂ) else 0))⟩
  · simpa [hc] using hp r c

noncomputable def cramerInverse {J : Type*} [Fintype J] [DecidableEq J]
    (P : Matrix J J ℂ) : Matrix J J ℂ :=
  fun i j => cramerNumerator P i j / P.det

theorem cramer_inverse_strict
    {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [DecidableEq J]
    (P : U → Matrix J J ℂ) (x : U)
    (hp : ∀ i j, ∃ D : U →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => P y i j) D x)
    (hd : (P x).det ≠ 0) (i j : J) :
    ∃ D : U →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => cramerInverse (P y) i j) D x := by
  obtain ⟨A,hA⟩ := cramer_numerator_strict P x hp i j
  obtain ⟨B,hB⟩ := strict_det_entries P x hp
  exact strict_inverse_entry_ratio _ _ x hd A B hA hB

#print axioms cramer_inverse_strict

end RectangularH3.ElevenCore
