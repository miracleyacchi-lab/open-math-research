import HigherActualRetainedRecordCharge0959

namespace RectangularH3.LowDeficit
open Module LinearMap

variable {H V : Type*} [Fintype H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem higher_mem_two_outside1104
    (P Q S : Submodule ℂ V) (hP : ¬ S ≤ P) (hQ : ¬ S ≤ Q) :
    ∃ z ∈ S, z ∉ P ∧ z ∉ Q := by
  classical
  obtain ⟨x,hx,hxP⟩ : ∃ x ∈ S, x ∉ P := by
    by_contra! h
    exact hP h
  obtain ⟨y,hy,hyQ⟩ : ∃ y ∈ S, y ∉ Q := by
    by_contra! h
    exact hQ h
  by_cases hxQ : x ∈ Q
  · by_cases hyP : y ∈ P
    · refine ⟨x+y,S.add_mem hx hy,?_,?_⟩
      · intro hz
        exact hxP ((P.add_mem_iff_left hyP).mp hz)
      · intro hz
        exact hyQ ((Q.add_mem_iff_right hxQ).mp hz)
    · exact ⟨y,hy,hyP,hyQ⟩
  · exact ⟨x,hx,hxP,hxQ⟩

/-- The two ordered crosses between distinct marks are two different cells.
Their values are simultaneously selectable in the two intended literal
tangent planes, with all shared cells independent at every one mark. -/
theorem higher_retained_shared_vectors1104
    (T : H → Submodule ℂ V)
    (hRoom : ∀ i j : H, i ≠ j →
      2 * Fintype.card H < finrank ℂ ↥(T i ⊓ T j)) :
    ∃ v : HigherCrossCell H → V,
      (∀ q, v q ∈ T q.val.1 ⊓ T q.val.2) ∧
      ∀ i : H, LinearIndepOn ℂ v {q | q.val.1 = i ∨ q.val.2 = i} := by
  classical
  let _ : Fintype (HigherCrossCell H) := Fintype.ofFinite _
  let inc (i : H) : Set (HigherCrossCell H) := {q | q.val.1 = i ∨ q.val.2 = i}
  let used (S : Finset (HigherCrossCell H)) (i : H) := (↑S : Set _) ∩ inc i
  have hCnt (S : Finset (HigherCrossCell H)) (i : H) (v : HigherCrossCell H → V)
      (hli : LinearIndepOn ℂ v (used S i)) :
      finrank ℂ (Submodule.span ℂ (v '' used S i)) ≤ 2 * Fintype.card H := by
    let _ : Fintype (used S i) := Fintype.ofFinite _
    let tag (q : used S i) : Bool × H :=
      if q.val.val.1 = i then (false,q.val.val.2) else (true,q.val.val.1)
    have htag : Function.Injective tag := by
      intro q t h
      have hq : q.val.val.1 = i ∨ q.val.val.2 = i := q.property.2
      have ht : t.val.val.1 = i ∨ t.val.val.2 = i := t.property.2
      apply Subtype.ext
      apply Subtype.ext
      by_cases h1 : q.val.val.1 = i <;> by_cases h2 : t.val.val.1 = i
      · have he : (false,q.val.val.2) = (false,t.val.val.2) := by simpa [tag,h1,h2] using h
        have ht' : q.val.val.2 = t.val.val.2 := congrArg (fun p : Bool × H => p.2) he
        exact Prod.ext (h1.trans h2.symm) ht'
      · simp [tag,h1,h2] at h
      · simp [tag,h1,h2] at h
      · have he : (true,q.val.val.1) = (true,t.val.val.1) := by simpa [tag,h1,h2] using h
        have ht' : q.val.val.1 = t.val.val.1 := congrArg (fun p : Bool × H => p.2) he
        exact Prod.ext ht' ((hq.resolve_left h1).trans (ht.resolve_left h2).symm)
    have hLI : LinearIndependent ℂ (fun q : used S i => v q.val) := hli
    rw [show v '' used S i = Set.range (fun q : used S i => v q.val) by
      ext w; exact ⟨fun ⟨q,hq,hw⟩ => ⟨⟨q,hq⟩,hw⟩,fun ⟨q,hq⟩ => ⟨q.val,q.property,hq⟩⟩,
      finrank_span_eq_card hLI]
    simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective tag htag
  have build (S : Finset (HigherCrossCell H)) :
      ∃ v : HigherCrossCell H → V, (∀ q ∈ S, v q ∈ T q.val.1 ⊓ T q.val.2) ∧
        ∀ i, LinearIndepOn ℂ v (used S i) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0,by simp,fun i => by simpa only [used,Finset.coe_empty,Set.empty_inter] using
        (linearIndepOn_empty ℂ (0 : HigherCrossCell H → V))⟩
    | @insert q S hq ih =>
      obtain ⟨v,hv,hli⟩ := ih
      let I := T q.val.1 ⊓ T q.val.2
      have hout (i : H) : ¬ I ≤ Submodule.span ℂ (v '' used S i) := by
        intro h
        have h₁ := Submodule.finrank_mono h
        have h₂ := hCnt S i v (hli i)
        exact (not_le_of_gt (hRoom q.val.1 q.val.2 q.property)) (h₁.trans h₂)
      obtain ⟨z,hz,hzi,hzj⟩ := higher_mem_two_outside1104 _ _ I (hout q.val.1) (hout q.val.2)
      let u : HigherCrossCell H → V := Function.update v q z
      have hua (j : HigherCrossCell H) (hj : j ∈ S) : u j = v j :=
        Function.update_of_ne (a:=j) (a':=q) (fun h => hq (h ▸ hj)) z v
      have hu0 : u q = z := Function.update_self q z v
      refine ⟨u,?_,?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with he|he
        · subst e
          rwa [hu0]
        · rw [hua e he]
          exact hv e he
      · intro i
        have hi : LinearIndepOn ℂ u (used S i) := (hli i).congr (fun e he => (hua e he.1).symm)
        by_cases hqi : q ∈ inc i
        · have hset : used (insert q S) i = insert q (used S i) := by
            ext e
            by_cases he : e = q
            · subst e
              simp [used,hqi]
            · simp [used,he]
          rw [hset]
          apply hi.insert
          have himg : u '' used S i = v '' used S i :=
            Set.image_congr (fun e he => hua e he.1)
          rw [hu0,himg]
          rcases hqi with h|h
          · exact h ▸ hzi
          · exact h ▸ hzj
        · apply hi.mono
          intro e he
          rcases Finset.mem_insert.mp he.1 with h|h
          · exact (hqi (h ▸ he.2)).elim
          · exact ⟨h,he.2⟩
  obtain ⟨v,hv,hli⟩ := build Finset.univ
  refine ⟨v,fun q => hv q (Finset.mem_univ _),fun i => ?_⟩
  simpa only [used,Finset.coe_univ,Set.univ_inter] using hli i

#print axioms higher_retained_shared_vectors1104
end RectangularH3.LowDeficit
