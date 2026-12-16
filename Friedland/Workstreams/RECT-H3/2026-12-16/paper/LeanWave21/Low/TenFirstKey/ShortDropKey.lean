import Target

namespace RectangularH3.SubmissionWave21

def dropKey (l : List (ℕ×ℕ)) (v u : ℕ) : List (ℕ×ℕ) :=
  l.filter (fun j => decide (j≠(v,u)))

theorem seed_list_drop_iff {a v u : ℕ} {l : List (ℕ×ℕ)}
    (hseed : GridSpan a v (v+u) (expected a v (v+u))) :
    (∀ b d, (b,d)∈l → GridSpan a b (b+d) (expected a b (b+d))) ↔
    (∀ b d, (b,d)∈dropKey l v u → GridSpan a b (b+d) (expected a b (b+d))) := by
  constructor
  · intro h b d hm
    exact h b d (List.mem_filter.mp hm).1
  · intro h b d hm
    by_cases hk : (b,d)=(v,u)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
      exact hseed
    · exact h b d (List.mem_filter.mpr ⟨hm,decide_eq_true hk⟩)

#print axioms seed_list_drop_iff
end RectangularH3.SubmissionWave21
