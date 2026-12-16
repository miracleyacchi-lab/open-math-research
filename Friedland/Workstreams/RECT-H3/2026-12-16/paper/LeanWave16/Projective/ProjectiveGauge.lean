import ProjectiveMoveDual

/-! Literal first-order changes of a selected row arm. They fix the
selected second marks and every shared cell. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K X D H J L : Type*} [Field K] [Fintype J]

/-- The component at the distinguished output of a block-diagonal map. -/
def slice (F : Matrix D X K) : Matrix D (X×Option J) K :=
  of fun d p => p.2.elim (F d p.1) (fun _ => 0)

theorem slice_product [Fintype X] (F : Matrix D X K) (x : X → K) (y : Option J → K) :
    slice F *ᵥ product x y = y none • (F *ᵥ x) := by
  funext d
  simp only [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type,Fintype.sum_option,
    slice,Matrix.of_apply,Option.elim_none,Option.elim_some,product,zero_mul,
    Finset.sum_const_zero,add_zero,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [DecidableEq H] [DecidableEq L] [DecidableEq J]

/-- First-order precomposition on exactly the selected row h, sending
an unselected second direction to the distinguished column by t. -/
def gaugeOperator (h : Option H) (t : J → K) :
    Matrix ((Option H⊕L)×Option J) ((Option H⊕L)×Option J) K :=
  of fun z p => if z=(.inl h,none) ∧ p.1=.inl h then p.2.elim 0 t else 0

def rowGauge (F : Matrix D (Option H⊕L) K) (h : Option H) (t : J → K) :
    Matrix D ((Option H⊕L)×Option J) K :=
  of fun d z => if z.1=.inl h then F d (.inl h) * z.2.elim 0 t else 0

theorem gauge_product [Fintype L] [Fintype H]
    (F : Matrix D (Option H⊕L) K) (h : Option H) (t : J → K) :
    slice F * gaugeOperator h t = rowGauge F h t := by
  ext d z
  by_cases he : z.1=.inl h
  · simp [Matrix.mul_apply,slice,gaugeOperator,rowGauge,he]
  · simp [Matrix.mul_apply,slice,gaugeOperator,rowGauge,he]

/-- The evaluation rows (last selected direction first) of the chart. -/
def selected (w : J→H→K) (h : Option H) (j : Option J) : K :=
  h.elim (j.elim 1 (fun _ => 0)) (fun i => j.elim 0 (fun s => w s i))

variable [Fintype H] [Fintype L]

/-- Every selected pair cell is fixed, including all shared cells.
Not just a statement about independent scalar coordinates. -/
theorem gauge_fixes_crosses (w : J→H→K) (h h' h'' : Option H) (t : J → K)
    (ht : ∀ i, ∑ j, w j i * t j=0) :
    gaugeOperator (L:=L) h t *ᵥ product (Pi.single (.inl h') 1) (selected w h'') = 0 := by
  funext z
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type]
  by_cases hz : z=(Sum.inl h,none)
  · rw [hz]
    simp only [gaugeOperator,Matrix.of_apply,eq_self, true_and]
    simp_rw [ite_mul,zero_mul,← Finset.ite_sum_zero]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    rw [Fintype.sum_option]
    cases h'' with
    | none => simp [product,selected]
    | some i =>
      by_cases hh : h=h'
      · subst h'
        simpa [product,selected,mul_comm] using ht i
      · simp [product,selected,hh]
  · simp [gaugeOperator,hz]

omit [DecidableEq J] in
/-- The literal row gauge pairing is the row equation of the annihilator. -/
theorem gauge_pair [Fintype D]
    (F : Matrix D (Option H⊕L) K) (w : J → H → K)
    (α : Alpha H J D K) (β : Beta H L D K)
    (h : Option H) (t : J → K) :
    pairing (of fun z d => coeff w α β z.2 z.1 d) (rowGauge F h t) =
      (fun j => ∑ d, α h (some j) d * F d (.inl h)) ⬝ᵥ t := by
  unfold pairing
  simp only [rowGauge,Matrix.of_apply,Fintype.sum_prod_type,mul_ite,mul_zero,
    ← Finset.ite_sum_zero]
  simp_rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  simp only [coeff,Sum.elim_inl,Fintype.sum_option,Option.elim_none,Option.elim_some,
    mul_zero,zero_add,dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

#print axioms gauge_product
#print axioms gauge_fixes_crosses
#print axioms gauge_pair
end
end RectangularH3.Projective
