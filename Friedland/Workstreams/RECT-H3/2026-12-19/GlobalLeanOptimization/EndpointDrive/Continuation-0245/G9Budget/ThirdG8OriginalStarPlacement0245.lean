import ThirdG8ActualGuardedBook0134
import ThirdG8ActualSingleStarCost0245
import Mathlib.Data.List.OfFn

namespace RectangularH3.ThirdG9
noncomputable section
variable {C : Type*} {s : ℕ}

/-- Cardinal of an original donor fibre, with the instance used by
its previously accepted chronological order equivalence. -/
def g8LiteralFibreLength0245 (s : ℕ) (part : ℕ → C) (b : C) : ℕ :=
  @Fintype.card {i : Fin s // part i.val=b}
    (@Subtype.fintype (Fin s) (fun i => part i.val=b) (fun _ => Classical.propDecidable _) _)

abbrev G8OriginalStarPlacement0245 (s : ℕ) (part : ℕ → C) :=
  ∀ b : C, Option (Fin (g8LiteralFibreLength0245 s part b))

/-- Deliver at most one star from each original donor. The selected
predicate lives on the original raw labels, not on fresh test variables. -/
def g8_original_star_selector0245 (part : ℕ → C)
    (slot : G8OriginalStarPlacement0245 s part) (j : ℕ) : Prop :=
  ∃ (b : C) (i : Fin (g8LiteralFibreLength0245 s part b)),
    slot b = some i ∧ ((g8FibreOrder0134 (s:=s) part b) i).val.val = j

theorem g8_original_star_selector_iff0245 (part : ℕ → C)
    (slot : G8OriginalStarPlacement0245 s part) (b : C)
    (i : Fin (g8LiteralFibreLength0245 s part b)) :
    g8_original_star_selector0245 part slot ((g8FibreOrder0134 (s:=s) part b) i).val.val ↔
      slot b = some i := by
  constructor
  · rintro ⟨c,j,hj,hh⟩
    have hb : c = b := by
      have e₁ := ((g8FibreOrder0134 (s:=s) part c) j).property
      have e₂ := ((g8FibreOrder0134 (s:=s) part b) i).property
      rw [hh,e₂] at e₁
      exact e₁.symm
    subst c
    have hij : j=i := (g8FibreOrder0134 (s:=s) part b).injective
      (Subtype.ext (Fin.ext hh))
    simpa only [hij] using hj
  · exact fun h => ⟨b,i,h,rfl⟩

def g8_original_star_shape0245 (part : ℕ → C) (slot : G8OriginalStarPlacement0245 s part)
    (b : C) : G8SingleStarFibre0245 :=
  match slot b with
  | none => .ordinary (g8LiteralFibreLength0245 s part b)
  | some i => .picked i.val (g8LiteralFibreLength0245 s part b-i.val-1)

private theorem ofFn_unique_star0245 {n : ℕ} (i : Fin n) :
    (List.ofFn (fun j : Fin n => decide (j=i))) =
      List.replicate i.val false ++ true::List.replicate (n-i.val-1) false := by
  classical
  have hlen : (List.ofFn (fun j : Fin n => decide (j=i))).length =
      (List.replicate i.val false ++ true::List.replicate (n-i.val-1) false).length := by
    simp only [List.length_ofFn,List.length_append,List.length_replicate,List.length_cons]
    have h := i.isLt
    omega
  apply List.ext_getElem hlen
  intro j hj hk
  have hjn : j<n := by simpa only [List.length_ofFn] using hj
  rw [List.getElem_ofFn]
  by_cases h1 : j < i.val
  · rw [List.getElem_append_left (by simpa only [List.length_replicate] using h1),
      List.getElem_replicate]
    apply decide_eq_false_iff_not.mpr
    intro h
    have he : j=i.val := congrArg Fin.val h
    omega
  · rw [List.getElem_append_right (by simpa only [List.length_replicate] using Nat.le_of_not_lt h1)]
    simp only [List.length_replicate]
    by_cases he : j=i.val
    · simp [he]
    · have hs : j-i.val ≠ 0 := by omega
      have hsu : j-i.val = (j-i.val-1)+1 := by omega
      have hlt : j-i.val-1 < n-i.val-1 := by omega
      have hdec : decide ((⟨j,hjn⟩ : Fin n)=i) = false := by
        exact decide_eq_false_iff_not.mpr fun h => he (congrArg Fin.val h)
      rw [hdec]
      symm
      rw [List.getElem_eq_iff,hsu,List.getElem?_cons_succ,List.getElem?_replicate_of_lt hlt]

/-- Read the one-star-per-donor degree from the actual chronological
fibre. In particular, the number of later original labels is exactly
its delivered degree, not the size of an independently chosen block. -/
theorem g8_original_star_shape_flags0245 (part : ℕ → C)
    (slot : G8OriginalStarPlacement0245 s part) (b : C) :
    g8ActualFibreSelections0134 (s:=s) part (g8_original_star_selector0245 part slot) b =
      (g8_original_star_shape0245 part slot b).flags := by
  classical
  unfold g8ActualFibreSelections0134 g8_original_star_shape0245
  have hE : (List.ofFn (fun i : Fin (g8LiteralFibreLength0245 s part b) =>
      decide (g8_original_star_selector0245 part slot ((g8FibreOrder0134 (s:=s) part b) i).val.val))) =
      List.ofFn (fun i => decide (slot b=some i)) := by
    congr 1
    funext i
    simp only [g8_original_star_selector_iff0245]
  erw [hE]
  cases hs : slot b with
  | none => simp [G8SingleStarFibre0245.flags,List.ofFn_const]
  | some i =>
    simp only [G8SingleStarFibre0245.flags,Option.some.injEq]
    simpa only [eq_comm] using ofFn_unique_star0245 i

#print axioms g8_original_star_selector_iff0245
#print axioms g8_original_star_shape_flags0245
end
end RectangularH3.ThirdG9
