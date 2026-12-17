import ProjectiveRawSupport
/-! Exact interpretation of the chart selectors and row gauges. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L C V : Type*} [Field K] [Fintype H] [Fintype L] [Fintype C]
  [Fintype V] [DecidableEq H] [DecidableEq L] [DecidableEq C]
  {O D : C → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [∀ j, Fintype (O j)]

/-- A row increment can move only within a marked row and kills every
selected column there. Adding identity fixes all crosses and the tail. -/
def allowedRows (es : H ↪ C) (Y : Matrix C C K) (A : Matrix (Rim H L C) (Rim H L C) K) : Prop :=
  (∀ i j, (∀ h : H, ¬ (i.1=.inl h ∧ j.1=.inl h)) → A i j = 0) ∧
  (∀ a c h, ∑ j, A (.inl a,c) (.inl a,j) * Y j (es h) = 0)

theorem allowedRows_zero (es : H ↪ C) (Y : Matrix C C K) :
    allowedRows (L:=L) es Y 0 := by
  constructor <;> simp

theorem allowedRows_mixed (es : H ↪ C) (Y : Matrix C C K)
    (A : V → Matrix (Rim H L C) (Rim H L C) K)
    (h : ∀ v, allowedRows es Y (A v)) (z : V → K) (t : K) :
    allowedRows es Y (t • ∑ i,z i • A i) := by
  constructor
  · intro i j hij
    simp [Matrix.sum_apply,fun v => (h v).1 i j hij]
  · intro a c h'
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,fun v => (h v).2 a c h',mul_zero,Finset.sum_const_zero]

theorem raw_rows_allowed (es : H ↪ C) (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (p : ChartInputs H L C K D) (v : Outputs (Direction es O D L)) :
    allowedRows es p.2.1 ((rawChart es eb p).gauge v) := by
  rcases v with ⟨i,s⟩
  rcases s with w|o|o|⟨a,r⟩
  · exact allowedRows_zero _ _
  · exact allowedRows_zero _ _
  · exact allowedRows_zero _ _
  change allowedRows _ _ (gaugeColumn i (.inl a) (fun j => p.2.1.adjugate r.val j))
  constructor
  · intro z t hzt
    have hh : ¬ (z=(.inl a,i) ∧ t.1=.inl a) := by
      rintro ⟨rfl,ht⟩
      exact hzt a ⟨rfl,ht⟩
    simp [gaugeColumn,hh]
  · intro a' c h
    by_cases ha : a'=a
    · subst a'
      by_cases hc : c=i
      · subst c
        simpa [gaugeColumn] using gauge_rows_preserve_selected es p.2.1 r h
      · simp [gaugeColumn,hc]
    · simp [gaugeColumn,ha]

theorem selector_eval (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (B : ∀ j, Matrix (D j) (D j) K) (s : Rim H L C → K) (j : C) (d : D j) :
    (chartSelector eb B *ᵥ s) ⟨j,d⟩ =
      (B j *ᵥ (fun k => s (eb j (.inr k),j))) d := by
  let F : Matrix (D j) (Axis H L) K := of fun k z => if z = eb j (.inr k) then 1 else 0
  have hf : F *ᵥ (fun z => s (z,j)) = (fun k => s (eb j (.inr k),j)) := by
    funext k
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [F,Matrix.of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
  rw [← hf,Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type,chartSelector,
    Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem selector_onto_and_exact (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (B : ∀ j, Matrix (D j) (D j) K) (hB : ∀ j,(B j).det ≠ 0) :
    Function.Surjective (chartSelector eb B).mulVec ∧
    (∀ s : Rim H L C → K, chartSelector eb B *ᵥ s = 0 ↔
      ∀ i, i ∉ Set.range (ownerSel eb) → s i = 0) := by
  constructor
  · intro y
    have hs (j : C) := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hB j)))
    choose v hv using fun j => hs j (fun k => y ⟨j,k⟩)
    let f (s : Rim H L C) := ((eb s.2).symm s.1).elim (fun _ => 0) (v s.2)
    refine ⟨f,?_⟩
    funext ⟨j,d⟩
    rw [selector_eval]
    simpa [f] using congrFun (hv j) d
  · intro s
    refine ⟨raw_selector_support eb B hB s,?_⟩
    intro hs
    funext ⟨j,d⟩
    have hzero : (fun k => s (eb j (.inr k),j)) = 0 := by
      funext k
      apply hs
      rintro ⟨⟨j',o⟩,he⟩
      change (eb j' (.inl o),j') = (eb j (.inr k),j) at he
      have hj := (Prod.mk.inj he).2
      subst j'
      exact Sum.inl_ne_inr ((eb j).injective (Prod.mk.inj he).1)
    rw [selector_eval,hzero,Matrix.mulVec_zero]
    rfl

#print axioms raw_rows_allowed
#print axioms selector_onto_and_exact
end
end RectangularH3.Projective
