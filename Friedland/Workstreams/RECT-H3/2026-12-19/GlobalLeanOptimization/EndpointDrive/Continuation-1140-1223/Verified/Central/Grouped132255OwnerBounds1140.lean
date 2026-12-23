import Grouped132255Slack1140
namespace RectangularH3.Backwards107
open EarlyTransport46

/-- Every possible owner profile for the old grouped gate is confined to
[5,17], not merely those profiles encountered in a numerical search. -/
theorem grouped132255_owner_bounds1140 {M : Fin 13→ℕ} {n : ℕ}
    {d : Fin 13→Fin n} {A : Fin 13→Fin 13→ℕ}
    (h : GroupedBudget0411 22 55 179 M d A) :
    (∀ g,5≤M g ∧ M g≤17) ∧ (∀ i,(d i).val≤12) := by
  have high (g : Fin 13) : M g≤17 := by
    have hM : M g≤22 := h.2.2.2.2.1 g
    have hp : M ((finRotate 13).symm g)≤22 :=
      h.2.2.2.2.1 _
    have hsum : 22≤M g+M ((finRotate 13).symm g) := h.2.2.2.2.2.2.1 g
    have hn := grouped132255_need_lower1140 h g
    unfold groupedNeed1322551140 at hn
    by_contra! hb
    have he : M g=18 ∨ M g=19 ∨ M g=20 ∨ M g=21 ∨ M g=22 := by omega
    rcases he with he|he|he|he|he <;> rw [he] at hn hsum <;> omega
  refine ⟨?_,?_⟩
  · intro g
    have hp:=high ((finRotate 13).symm g)
    have hs : 22≤M g+M ((finRotate 13).symm g) := h.2.2.2.2.2.2.1 g
    exact ⟨by omega,high g⟩
  · intro i
    have hs : 22-M (finRotate 13 i)+(d i).val=M i :=
      h.2.2.2.2.2.2.2.1 i
    have hp:=high i
    have hq:=high (finRotate 13 i)
    omega

#print axioms grouped132255_owner_bounds1140
end RectangularH3.Backwards107
