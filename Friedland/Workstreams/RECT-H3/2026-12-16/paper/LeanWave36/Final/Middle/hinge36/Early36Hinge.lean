import Early34Mosaic
import Early35Unit

/-! Two- and three-panes at arbitrary integer height j. This supplies
the owner side of a marked-layer construction above density one. -/
namespace RectangularH3.Middle36
open Split26 Wide29 Middle34 Middle35
variable {a b m w j r y z l : ℕ}

/-- Exact 2j by 3 by (2j+1) frame from j genuine blocks of three marks. -/
theorem frame_three (hj : 1≤j) :
    NatRealized (2*j) 3 (2*j+1) (3*j) 0 0 0 := by
  have h : NatRealized 3 2 2 0 0 3 3 := realized_ab (realized_bc small_realized)
  have g := pure_cross h (j-1)
  have t := marked_layer (r:=3) (y:=0) (by decide : 1≤3) (by decide) g
  rw [show 3+2*(j-1)=2*j+1 by omega,show 3*(j-1)=3*j-3 by omega] at t
  have f : Fits 3 (2*j+1) (3*j) 2 3 := fun _ => realized_bc t
  exact realized_ab (((f.copies j) le_rfl).close le_rfl)

/-- Both pane sizes consume exactly j(w−(2j−2)) labels globally. -/
theorem paired_height (hj : 2≤j) (hw : 2*j+1≤w) (hy : j*w=j*(2*j-2)+y) :
    Fits (2*j) w y 2 (2*j) ∧ Fits (2*j) w y 3 (3*j) := by
  have h₂ : NatRealized (2*j) 2 (2*j) (2*j) 0 0 0 :=
    matrix_frame (by omega) (by rw [show 2-1=1 by decide,Nat.mul_one];omega)
  have h₃ := frame_three (by omega : 1≤j)
  constructor
  · refine anchor_cell (by decide) (by omega) (by omega) (by omega)
      (by omega : 2*j≤w) ?_ h₂ ?_
    · rw [show 2*(2*j)-2*j=2*j by omega,Nat.add_zero,
        Nat.mul_comm 2 (2*j),←Nat.mul_add,show 2*j-2+2=2*j by omega]
    · rw [show 2*(2*j)-2*j=2*j by omega,Nat.mul_assoc,Nat.mul_assoc,hy,Nat.mul_add]
  · refine anchor_cell (by decide) (by omega) (by omega) (by omega) hw ?_ h₃ ?_
    · rw [show 3*(2*j)-3*j=3*j by omega,Nat.add_zero (3*j),
        Nat.mul_comm 3 (3*j),←Nat.mul_add,show 2*j-2+3=2*j+1 by omega]
    · rw [show 3*(2*j)-3*j=3*j by omega,Nat.mul_assoc,Nat.mul_assoc,hy,Nat.mul_add]

theorem whole_height (hj : 2≤j) (hw : 2*j+1≤w)
    (hy : j*w=j*(2*j-2)+y) (hl : l≠1) : Fits (2*j) w y l (j*l) := by
  by_cases h : l=0
  · subst l
    rw [Nat.mul_zero]
    exact Fits.empty _ _ _
  obtain ⟨i,n,he⟩ := coin (by decide : 0<2) (by omega : 2*(2-1)≤l)
  obtain ⟨p,q⟩ := paired_height hj hw hy
  rw [he,show j*(2*i+(2+1)*n)=2*j*i+3*j*n by ring]
  exact (p.copies i).add (q.copies n)

/-- The residual pure B×C rectangle receives exactly one genuine B-arm
from every full owner. No arbitrary new linear maps are appended. -/
theorem mark_height (hj : 2≤j) (hw : 2*j+1≤w)
    (hy : j*w=j*(2*j-2)+(y+j*l)) (hl : l≠1)
    (h : NatRealized (2*j) m w 0 0 (y+j*l) z) :
    NatRealized (2*j) (l+m) w (j*l) 0 y z := by
  have f := whole_height hj hw hy hl (by omega : j*l≤y+j*l)
  unfold Wide29.Piece at f
  rw [Nat.add_sub_cancel] at f
  have k := realized_nat_split (2*j) w l m (j*l) 0 0 0 0 z y
    (by rw [Nat.add_zero];exact realized_bc f) (realized_bc h)
  rw [Nat.zero_add z] at k
  exact realized_bc k

#print axioms frame_three
#print axioms paired_height
#print axioms whole_height
#print axioms mark_height
end RectangularH3.Middle36
