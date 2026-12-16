import ProjectiveAllTarget
import ProjectiveExclusive

/-! A concrete parameterization of the full marked-domain chart.
An outside owner's first vector is its genuine basis column; its second
factor is the corresponding coordinate axis. The selected second marks
come from one variable basis Y, retaining all shared cross cells. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {R K H L C : Type*} [CommRing R] [Field K] [Fintype C] [DecidableEq C]
  [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
  {O D : C → Type*} [∀ j,DecidableEq (D j)]

abbrev Axis (H L : Type*) := H⊕L
abbrev RecordDomain (H L C : Type*) := (H×C) ⊕ (L×H)

/-- The relevant coordinates are shared: an anchor row contains the full
Y-space, while a tail row contains only the selected second columns. -/
def recordSection (e : H ↪ C) (Y : Matrix C C R) :
    Matrix (Axis H L×C) (RecordDomain H L C) R :=
  of fun (a,c) t => t.elim
    (fun p => if a=.inl p.1 then Y c p.2 else 0)
    (fun p => if a=.inr p.1 then Y c (e p.2) else 0)

def ChartInputs (H L C R : Type*) (D : C→Type*) :=
  (C → Matrix (Axis H L) (Axis H L) R) × Matrix C C R × (∀ j,Matrix (D j) (D j) R)

variable [∀ j,Fintype (D j)]

def chartSelector (e : ∀ j,O j⊕D j ≃ Axis H L)
    (frame : ∀ j,Matrix (D j) (D j) R) :
    Matrix (Outputs D) (Axis H L×C) R :=
  of fun j z => if j.1=z.2 then
    (frame j.1 * (of (fun d a => if a=e j.1 (.inr d) then 1 else 0) : Matrix (D j.1) (Axis H L) R)) j.2 z.1
    else 0

/-- Four kinds of actual motions, each with a specified output. -/
abbrev Direction (e : H ↪ C) (O D : C→Type*) (L : Type*) (j : C) :=
  (D j × Outputs D) ⊕ ((O j × Axis H L) ⊕ ((Σ i,O i) ⊕ (H × Retained e)))

def axisProduct {R : Type*} [CommRing R] (x : Axis H L→R) (j : C) :
    Axis H L×C → R := fun z => if z.2=j then x z.1 else 0

def oneSlot {R : Type*} [CommRing R] (t : Axis H L×C) (u : Axis H L×C→R) :
    Matrix (Axis H L×C) (Axis H L×C) R :=
  of fun i j => if j=t then u i else 0

def elementaryFrame (j : C) (d : D j) (w : Outputs D) :
    Matrix (Outputs D) (Outputs D) R := by
  classical
  exact of fun i k => if i=⟨j,d⟩ ∧ k=w then 1 else 0

def gaugeColumn (j : C) (a : Axis H L) (ψ : C→R) : Matrix (Axis H L×C) (Axis H L×C) R :=
  of fun z t => if z=(a,j) ∧ t.1=a then ψ t.2 else 0

def rawChart (es : H ↪ C) (eb : ∀ j,O j⊕D j≃Axis H L) (p : ChartInputs H L C R D) :
    ChartDirections R (Axis H L×C) (Outputs D) (RecordDomain H L C)
      (Outputs (Direction es O D L)) :=
  ⟨blockDiagonal p.1,chartSelector eb p.2.2,recordSection es p.2.1,
    fun ⟨j,s⟩ => s.elim (fun w => elementaryFrame j w.1 w.2) (fun _ => 0),
    fun ⟨j,s⟩ => s.elim (fun _ => 0)
      (Sum.elim
        (fun p => oneSlot (eb j (.inl p.1),j) (axisProduct (Pi.single p.2 1) j))
        (Sum.elim
          (fun o => oneSlot (eb o.1 (.inl o.2),o.1) (axisProduct ((p.1 o.1).col (eb o.1 (.inl o.2))) j))
          (fun _ => 0))),
    fun ⟨j,s⟩ => s.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0)
        (fun q => gaugeColumn j (.inl q.1) (fun t => p.2.1.adjugate q.2.val t))))⟩

/-- The normalized gauge coordinates annihilate every selected second
mark already at the polynomial level. -/
theorem gauge_rows_preserve_selected (es : H ↪ C) (Y : Matrix C C R) (r : Retained es)
    (h : H) :
    ∑ j, Y.adjugate r.val j * Y j (es h) = 0 := by
  rw [← Matrix.mul_apply,Matrix.adjugate_mul,Matrix.smul_apply]
  have hr : r.val ≠ es h := fun h' => r.property ⟨h,h'.symm⟩
  simp [hr]

theorem axisProduct_literal (x : Axis H L→K) (j : C) :
    axisProduct x j = product x (Pi.single j 1) := by
  funext z
  by_cases h : z.2=j <;> simp [axisProduct,product,h]

theorem oneSlot_literal (t : Axis H L×C) (x : Axis H L→K) (j : C) :
    oneSlot t (axisProduct x j) = singleColumn t (product x (Pi.single j 1)) := by
  rw [axisProduct_literal]
  rfl

theorem gaugeColumn_literal (j : C) (a : Axis H L) (ψ : C→K) :
    gaugeColumn j a ψ = receivingGauge j a ψ := rfl

#print axioms gauge_rows_preserve_selected
#print axioms axisProduct_literal
end
end RectangularH3.Projective
