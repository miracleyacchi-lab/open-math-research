import ActualJacobian28

/-! A symmetric space defined without selecting a conormal or a basis:
    add all marked radials and the pair-tangent components, separately
    at each label, of every genuine addition-Jacobian relation. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

def component28 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    (Vel28 r a b c → ℂ) →ₗ[ℂ] (Fin b → Fin a → ℂ) :=
  (pairMap28 (z ∘ Sum.inl) i).comp
    ((LinearMap.pi (fun k : Fin a => LinearMap.proj (i,Sum.inl k))).prod
      (LinearMap.pi (fun j : Fin b => LinearMap.proj (i,Sum.inr (Sum.inl j)))))

def trueSpace28 (z : TripleMarks28 r a b c → ℂ) : Submodule ℂ (Fin b → Fin a → ℂ) :=
  Submodule.span ℂ (Set.range (Radial25 (z ∘ Sum.inl))) ⊔
    ⨆ i, (jacKernel28 z).map (component28 z i)

theorem true_radial28 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    Radial25 (z ∘ Sum.inl) i ∈ trueSpace28 z :=
  Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))

theorem true_component28 (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (u : Vel28 r a b c → ℂ) (hu : u ∈ jacKernel28 z) :
    component28 z i u ∈ trueSpace28 z := by
  apply Submodule.mem_sup_right
  exact (le_iSup (fun i => (jacKernel28 z).map (component28 z i)) i)
    (Submodule.mem_map.mpr ⟨u,hu,rfl⟩)

theorem true_stable28 (z : TripleMarks28 r a b c → ℂ) (τ : Equiv.Perm (Fin r)) :
    trueSpace28 (z ∘ moveTriples28 a b c τ) ≤ trueSpace28 z := by
  refine sup_le (Submodule.span_le.mpr ?_) (iSup_le ?_)
  · rintro _ ⟨i,rfl⟩
    exact true_radial28 z (τ i)
  · intro i
    rintro _ ⟨u,hu,rfl⟩
    have h := true_component28 z (τ i) _ (move_jac28 z τ u hu)
    have he : component28 z (τ i) (u ∘ moveVel28 a b c τ.symm) =
        component28 (z ∘ moveTriples28 a b c τ) i u := by
      funext j k
      simp [component28,moveTriples28,moveVel28,pairMap28]
    rwa [he] at h

abbrev TrueCols28 (r a b c : ℕ) := Fin r ⊕ (Fin r × Vel28 r a b c)

def trueCols28 (z : TripleMarks28 r a b c → ℂ)
    (K : Matrix (Vel28 r a b c) (Vel28 r a b c) ℂ) :
    TrueCols28 r a b c → Fin b → Fin a → ℂ :=
  Sum.elim (Radial25 (z ∘ Sum.inl)) (fun s => component28 z s.1 (K.col s.2))

theorem true_span28 (z : TripleMarks28 r a b c → ℂ)
    (K : Matrix (Vel28 r a b c) (Vel28 r a b c) ℂ)
    (hK : LinearMap.range K.mulVecLin = jacKernel28 z) :
    Submodule.span ℂ (Set.range (trueCols28 z K)) = trueSpace28 z := by
  rw [Matrix.range_mulVecLin] at hK
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i|⟨i,l⟩,rfl⟩
    · exact true_radial28 z i
    · apply true_component28 z i (K.col l)
      rw [← hK]
      exact Submodule.subset_span (Set.mem_range_self l)
  · refine sup_le (Submodule.span_le.mpr ?_) (iSup_le ?_)
    · rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f := trueCols28 z K) (Sum.inl i))
    · intro i
      rw [← hK,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨l,rfl⟩,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f := trueCols28 z K) (Sum.inr (i,l)))

#print axioms true_radial28
#print axioms true_component28
#print axioms true_stable28
#print axioms true_span28
end
end RectangularH3.FortyEight
