import Target

/-! Narrow the final proof graph without normalizing a filtered problem
list at each deletion.  This is ordinary elimination on list membership.
The entry order and duplicates are immaterial; no membership oracle,
sort, test on dimensions, or geometric assumption is introduced. -/
namespace RectangularH3.SubmissionWave36

abbrev AllSeeds (a : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ b d, (b,d) ∈ l → GridSpan a b (b+d) (expected a b (b+d))

theorem popSeed {a b d : ℕ} {tail : List (ℕ × ℕ)}
    (cert : GridSpan a b (b+d) (expected a b (b+d))) :
    AllSeeds a ((b,d) :: tail) ↔ AllSeeds a tail := by
  constructor
  · intro h j e he
    exact h j e (List.mem_cons.mpr (Or.inr he))
  · intro h j e he
    rcases List.mem_cons.mp he with eq|hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact cert
    · exact h j e hm

theorem pairSeeds {a b c d e : ℕ}
    (first : GridSpan a b (b+d) (expected a b (b+d)))
    (second : GridSpan a c (c+e) (expected a c (c+e))) :
    AllSeeds a [(b,d),(c,e)] := by
  apply (popSeed (a:=a) (b:=b) (d:=d) first).mpr
  apply (popSeed (a:=a) (b:=c) (d:=e) second).mpr
  intro j u hm
  cases hm

#print axioms popSeed
#print axioms pairSeeds
end RectangularH3.SubmissionWave36
