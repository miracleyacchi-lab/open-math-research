import MotionObstruction29

/-! Distinguish actual kernel projection J_i from the larger geometric
    space B_i of *all* tangents inside the true span. We always quotient
    by all marked radials. No equality of J_i and B_i is assumed. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r d H : ℕ}

def localPlane30 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  (LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ trueSpace28 z).map (radialSpan28 z).mkQ

def LocalMotion30 (d : ℕ) (i : Fin r) (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin d → Vel28 r a b c → ℂ, (∀ l, component28 z i (u l) ∈ trueSpace28 z) ∧
    LinearIndependent ℂ (fun l => (radialSpan28 z).mkQ (component28 z i (u l)))

theorem in_tangent30 (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (u : Vel28 r a b c → ℂ) :
    component28 z i u ∈ LinearMap.range (pairMap28 (z ∘ Sum.inl) i) :=
  ⟨(fun k => u (i,Sum.inl k),fun j => u (i,Sum.inr (Sum.inl j))),rfl⟩

def packLocal30 (r c : ℕ) (u : Fin a ⊕ Fin b → ℂ) : Vel28 r a b c → ℂ :=
  fun v => v.2.elim (u ∘ Sum.inl) (Sum.elim (u ∘ Sum.inr) 0)

theorem local_rank30 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    LocalMotion30 d i z ↔ d ≤ finrank ℂ (localPlane30 z i) := by
  constructor
  · rintro ⟨u,hu,hi⟩
    have h : Submodule.span ℂ (Set.range
        (fun l => (radialSpan28 z).mkQ (component28 z i (u l)))) ≤ localPlane30 z i := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact ⟨_,⟨in_tangent30 _ _ _,hu l⟩,rfl⟩
    simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono h
  · intro h
    let J := localPlane30 z i
    let B := Module.finBasis ℂ J
    let e := Fin.castLEEmb h
    have hk (l : Fin d) : ∃ u, component28 z i u ∈ trueSpace28 z ∧
        (radialSpan28 z).mkQ (component28 z i u) = (B (e l)).val := by
      obtain ⟨_,⟨⟨⟨x,y⟩,rfl⟩,hs⟩,he⟩ := (B (e l)).property
      exact ⟨packLocal30 r c (Sum.elim x y),hs,he⟩
    choose u hu he using hk
    refine ⟨u,hu,?_⟩
    simp_rw [he]
    exact (B.linearIndependent.map' J.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp e e.injective

theorem local_bounds30 (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hd : finrank ℂ (trueSpace28 z) = r + H) (i : Fin r) :
    finrank ℂ (motion29 z i) ≤ finrank ℂ (localPlane30 z i) ∧
    finrank ℂ (localPlane30 z i) ≤ H := by
  have le : localPlane30 z i ≤ (trueSpace28 z).map (radialSpan28 z).mkQ :=
    Submodule.map_mono inf_le_right
  have h := Submodule.finrank_mono le
  have hR : finrank ℂ (radialSpan28 z) = r := by
    unfold radialSpan28
    rw [finrank_span_eq_card hr,Fintype.card_fin]
  have he := quotient_above28 (trueSpace28 z) (radialSpan28 z) le_sup_left
  refine ⟨Submodule.finrank_mono (Submodule.map_mono ?_),by omega⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨in_tangent30 _ _ _,true_component28 z i _ hu⟩

theorem local_cost30 (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hr : Radial25 (z ∘ Sum.inl) i ≠ 0) (hd : d ≤ finrank ℂ (localPlane30 z i)) :
    finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (trueSpace28 z).mkQ)
      + d + 2 ≤ a+b := by
  obtain ⟨u,hu,hi⟩ := (local_rank30 z i).mpr hd
  let T := LinearMap.range (pairMap28 (z ∘ Sum.inl) i)
  have ht (l) : component28 z i (u l) ∈ T ⊓ trueSpace28 z := ⟨in_tangent30 _ _ _,hu l⟩
  have h := fiber_cost28 (trueSpace28 z) (radialSpan28 z) T _ hr
    (true_radial28 z i) (Submodule.subset_span (Set.mem_range_self i))
    (pair_radial28 _ i) _ ht hi
  rw [Fintype.card_fin] at h
  have h' := pair_size28 _ i hr
  unfold T at h
  omega

#print axioms local_rank30
#print axioms local_bounds30
#print axioms local_cost30
end
end RectangularH3.FortyEight
