import ProjectiveDualSection

/-! Each concrete raw-chart velocity at a receiving column gives the
corresponding infinitesimal equation of the paper, with a common Q and J. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L C I T : Type*} [Field K]
  [Fintype H] [Fintype L] [Fintype C] [Fintype I] [Fintype T]
  [DecidableEq H] [DecidableEq L] [DecidableEq C]
  {O D : C → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

def recv (A : Matrix (Outputs D) I K) (j : C) : Matrix (D j) I K :=
  of fun d i => A ⟨j,d⟩ i

theorem recv_mul (A : Matrix (Outputs D) I K) (j : C) (M : Matrix I T K) :
    recv (A*M) j = recv A j * M := rfl

abbrev Rim (H L C : Type*) := Axis H L × C

def rawTest (es : H ↪ C) (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (p : ChartInputs H L C K D) (J : Matrix (Rim H L C) (Rim H L C) K)
    (j : C) (u : Direction es O D L j) : Matrix (D j) (Rim H L C) K :=
  let r := rawChart es eb p
  let Q := r.selector * J
  let v := (⟨j,u⟩ : Outputs (Direction es O D L))
  recv (r.frame v * Q - Q * r.owner v * J + Q * r.gauge v) j

theorem rawTest_pull (es : H ↪ C) (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (p : ChartInputs H L C K D) (J : Matrix (Rim H L C) (Rim H L C) K)
    (j : C) (u : Direction es O D L j) (Z : Matrix (RecordDomain H L C) (D j) K) :
    pairing Z (of fun d t => localRows (actualMatrix (rawChart es eb p) J) j (d,t) u) =
      pairing (recordSection es p.2.1 * Z) (rawTest es eb p J j u) :=
  pairing_section Z (recordSection es p.2.1) (rawTest es eb p J j u)

variable (es : H ↪ C) (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (p : ChartInputs H L C K D) (J : Matrix (Rim H L C) (Rim H L C) K)
    (j : C) (Z : Matrix (Rim H L C) (D j) K)
    (h : ∀ u, pairing Z (rawTest es eb p J j u)=0)
include h

theorem rawTest_frame :
    (chartSelector eb p.2.2 * J) * Z=0 := by
  classical
  ext w d
  have hh := h (.inl (d,w))
  simp only [rawTest,rawChart,Sum.elim_inl,Matrix.mul_zero,Matrix.zero_mul,
    sub_zero,add_zero,recv_mul,pairing_comp] at hh
  have he : recv (elementaryFrame (R:=K) j d w) j =
      of (fun i x => if i=d then (if x=w then (1:K) else 0) else 0) := by
    ext a t
    by_cases ha : a=d <;> by_cases ht : t=w <;>
      simp [recv,elementaryFrame,ha,ht]
  rw [he] at hh
  simpa [pairing] using hh

theorem rawTest_first (o : O j) (a : Axis H L) :
    pairing Z (-(recv (chartSelector eb p.2.2 * J) j *
      singleColumn (eb j (.inl o),j) (product (Pi.single a (1:K)) (Pi.single j 1))*J)) = 0 := by
  have hh := h (.inr (.inl (o,a)))
  simp only [rawTest,rawChart,Sum.elim_inl,Sum.elim_inr,Matrix.mul_zero,Matrix.zero_mul,
    zero_sub,add_zero,oneSlot_literal] at hh
  exact hh

theorem rawTest_second (i : C) (o : O i) :
    pairing Z (-(recv (chartSelector eb p.2.2 * J) j *
      singleColumn (eb i (.inl o),i) (product ((p.1 i).col (eb i (.inl o))) (Pi.single j 1))*J)) = 0 := by
  have hh := h (.inr (.inr (.inl ⟨i,o⟩)))
  simp only [rawTest,rawChart,Sum.elim_inl,Sum.elim_inr,Matrix.mul_zero,Matrix.zero_mul,
    zero_sub,add_zero,oneSlot_literal] at hh
  exact hh

theorem rawTest_row (a : H) (ψ : C→K) (hY : p.2.1.det≠0)
    (hψ : ∀ h, ∑ i, ψ i * p.2.1 i (es h) = 0) :
    pairing Z (recv (chartSelector eb p.2.2 * J) j * gaugeColumn j (.inl a) ψ) = 0 := by
  obtain ⟨z,hz⟩ := legal_gauge_generated es p.2.1 hY ψ hψ j (Sum.inl (β:=L) a)
  rw [hz,Matrix.mul_sum]
  have hsum (X : Retained es → Matrix (D j) (Rim H L C) K) :
      pairing Z (∑ i, X i) = ∑ i, pairing Z (X i) := by
    simp only [pairing,Matrix.sum_apply,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
  rw [hsum]
  apply Finset.sum_eq_zero
  intro r _
  have hh := h (.inr (.inr (.inr (a,r))))
  simp only [rawTest,rawChart,Sum.elim_inr,Matrix.mul_zero,Matrix.zero_mul,
    sub_zero,zero_add,recv_mul] at hh
  rw [Matrix.mul_smul]
  have hsm (m : Matrix (D j) (Rim H L C) K) :
      pairing Z (z r • m) = z r * pairing Z m := by
    simp only [pairing,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    simp_rw [mul_left_comm (z r)]
  rw [hsm,recv_mul,hh,mul_zero]

#print axioms rawTest_frame
#print axioms rawTest_first
#print axioms rawTest_second
#print axioms rawTest_row
end
end RectangularH3.Projective
