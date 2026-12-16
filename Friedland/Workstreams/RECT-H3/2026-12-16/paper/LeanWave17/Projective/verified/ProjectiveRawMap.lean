import ProjectiveRawExclusive

/-! Map the one concrete block chart from its polynomial parameter ring
to a field, preserving its literal domain and its actual velocity rows. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K R S H L C : Type*} [Field K] [CommRing R] [CommRing S] [Fintype C]
  [DecidableEq C] [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
  {O D : C→Type*} [∀ j,Fintype (D j)] [∀ j,DecidableEq (D j)]

def ChartInputs.map (p : ChartInputs H L C R D) (f : R→+*S) :
    ChartInputs H L C S D := (fun j => (p.1 j).map f,p.2.1.map f,fun j => (p.2.2 j).map f)

theorem frameSelector_map (eb : ∀ j,O j⊕D j≃Axis H L)
    (B : ∀ j,Matrix (D j) (D j) R) (f : R→+*S) :
    (chartSelector eb B).map f = chartSelector eb (fun j => (B j).map f) := by
  ext ⟨j,d⟩ ⟨a,l⟩
  simp [chartSelector,Matrix.mul_apply,apply_ite f]

theorem section_map (es : H↪C) (Y : Matrix C C R) (f : R→+*S) :
    (recordSection (L:=L) es Y).map f = recordSection (L:=L) es (Y.map f) := by
  ext ⟨a,j⟩ t
  cases t <;> simp [recordSection,apply_ite f]

theorem rawChart_map (es : H↪C) (eb : ∀ j,O j⊕D j≃Axis H L)
    (p : ChartInputs H L C R D) (f : R→+*S) :
    (rawChart es eb p).map f = rawChart es eb (ChartInputs.map p f) := by
  unfold ChartDirections.map rawChart ChartInputs.map
  congr 1
  · exact blockDiagonal_map p.1 f (map_zero f)
  · exact frameSelector_map eb p.2.2 f
  · exact section_map es p.2.1 f
  · funext ⟨j,u⟩
    rcases u with w|o|o|g <;>
      ext i k <;> simp [elementaryFrame,apply_ite f]
  · funext ⟨j,u⟩
    rcases u with w|o|o|g <;>
      ext i k <;> simp [oneSlot,axisProduct,apply_ite f,Pi.single_apply,Matrix.col_apply]
  · have ha (i j : C) : f (p.2.1.adjugate i j) = (p.2.1.map f).adjugate i j :=
        congrFun (congrFun (RingHom.map_adjugate f p.2.1) i) j
    funext ⟨j,u⟩
    rcases u with w|o|o|g <;>
      ext i k <;> simp [gaugeColumn,apply_ite f,ha]

/-- One scalar for each basis, selected frame and output frame entry. -/
abbrev RawVariables (H L C : Type*) (D : C→Type*) :=
  (C×Axis H L×Axis H L) ⊕ ((C×C) ⊕ (Σ j,D j×D j))

def rawInputs (K H L C : Type*) [Field K] (D : C→Type*) :
    ChartInputs H L C (MvPolynomial (RawVariables H L C D) K) D :=
  (fun j => Matrix.of fun z t => X (.inl (j,z,t)),
    Matrix.of fun j k => X (.inr (.inl (j,k))),
    fun j => Matrix.of fun d t => X (.inr (.inr ⟨j,d,t⟩)))

theorem input_free (p : ChartInputs H L C K D) :
    ∃ x : RawVariables H L C D→K, ChartInputs.map (rawInputs K H L C D) (eval x)=p := by
  refine ⟨Sum.elim (fun z => p.1 z.1 z.2.1 z.2.2)
    (Sum.elim (fun z => p.2.1 z.1 z.2) fun z => p.2.2 z.1 z.2.1 z.2.2),?_⟩
  apply Prod.ext
  · funext j
    ext z t
    simp [ChartInputs.map,rawInputs]
  · apply Prod.ext
    · ext j k
      simp [ChartInputs.map,rawInputs]
    · funext j
      ext d t
      simp [ChartInputs.map,rawInputs]

#print axioms rawChart_map
#print axioms input_free
end
end RectangularH3.Projective
