import WordRanks31

/-! A star consists of the two sets of crossing products incident
    with a label. The diagonal products are already radial. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

def crossed31 (z : TripleMarks28 r a b c → ℂ) (i j : Fin r) : Pair31 a b :=
  fun n k => yMark28 z j n * xMark28 z i k

def incident31 (z : TripleMarks28 r a b c → ℂ) (I : Finset (Fin r)) :=
  Submodule.span ℂ {v | ∃ i j, (i ∈ I ∨ j ∈ I) ∧ crossed31 z i j = v}

def stars31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) := wordSpace31 u z ⊔ incident31 z I

theorem incident_le31 (z : TripleMarks28 r a b c → ℂ) (I : Finset (Fin r))
    (T : Submodule ℂ (Pair31 a b)) :
    incident31 z I ≤ T ↔ ∀ i j, i ∈ I ∨ j ∈ I → crossed31 z i j ∈ T := by
  constructor
  · exact fun h i j he => h (Submodule.subset_span (show crossed31 z i j ∈ {v | ∃ p q, (p ∈ I ∨ q ∈ I) ∧ crossed31 z p q = v} from ⟨i,j,he,rfl⟩))
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,he,rfl⟩
    exact h i j he

theorem incident_tangent31 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    incident31 z {i} ≤ LinearMap.range (pairMap28 (z ∘ Sum.inl) i) := by
  apply (incident_le31 _ _ _).mpr
  intro j k he
  simp only [Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · refine ⟨(0,yMark28 z k),?_⟩
    funext y x
    simp [pairMap28,crossed31,xMark28]
  · refine ⟨(xMark28 z j,0),?_⟩
    funext y x
    simp [pairMap28,crossed31,yMark28]

theorem stars_insert31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) (i : Fin r) :
    stars31 u z (insert i I) = stars31 u z I ⊔ incident31 z {i} := by
  have he : incident31 z (insert i I) = incident31 z I ⊔ incident31 z {i} := by
    have h_ext (U W : Submodule ℂ (Pair31 a b)) (h : ∀ T, U ≤ T ↔ W ≤ T) : U = W :=
      le_antisymm ((h W).mpr le_rfl) ((h U).mp le_rfl)
    apply h_ext
    intro T
    rw [sup_le_iff,incident_le31,incident_le31,incident_le31]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨fun j k hj => h j k (hj.imp Or.inr Or.inr),fun j k hj => h j k (hj.imp Or.inl Or.inl)⟩
    · rintro ⟨h,g⟩ j k ((hj|hj)|(hk|hk))
      · exact g j k (.inl hj)
      · exact h j k (.inl hj)
      · exact g j k (.inr hk)
      · exact h j k (.inr hk)
  unfold stars31
  rw [he,sup_assoc]

theorem stars_empty31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) :
    stars31 u z ∅ = wordSpace31 u z := by
  exact sup_eq_left.mpr ((incident_le31 _ _ _).mpr (by simp))

theorem stars_cross31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (full : ∀ S : Submodule ℂ (Pair31 a b), (∀ i j, crossed31 z i j ∈ S) → S = ⊤)
    (I : Finset (Fin r)) (hp : stars31 u z I ≠ ⊤) :
    ∃ i j, i ∉ I ∧ j ∉ I ∧ j ≠ i ∧
      stars31 u z I < stars31 u z (insert i I) ⊓ stars31 u z (insert j I) := by
  have h : ¬ ∀ i j, crossed31 z i j ∈ stars31 u z I := fun h => hp (full _ h)
  obtain ⟨i,hn⟩ := not_forall.mp h
  obtain ⟨j,he⟩ := not_forall.mp hn
  have hm (J : Finset (Fin r)) (hx : i ∈ J ∨ j ∈ J) : crossed31 z i j ∈ stars31 u z J :=
    (incident_le31 z J _).mp le_sup_right i j hx
  refine ⟨i,j,fun hi => he (hm I (.inl hi)),fun hj => he (hm I (.inr hj)),?_,?_⟩
  · rintro rfl
    exact he (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.subset_span (Set.mem_range_self _))))
  · apply lt_of_le_not_ge
    · rw [stars_insert31,stars_insert31]
      exact le_inf le_sup_left le_sup_left
    · exact fun hs => he (hs ⟨hm _ (.inl (Finset.mem_insert_self _ _)),
        hm _ (.inr (Finset.mem_insert_self _ _))⟩)

#print axioms incident_le31
#print axioms incident_tangent31
#print axioms stars_insert31
#print axioms stars_empty31
#print axioms stars_cross31
end
end RectangularH3.FortyEight
