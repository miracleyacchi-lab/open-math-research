import PencilSteinerGrid
import PlateauEndpoint
import PencilTriGate

namespace RectangularH3.ShortPencil.Steiner
open scoped Nat

theorem grid_projected_design {s m d f n r c : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (hproj : c≤3*n) (hmark : n*(3*s+1)≤r)
    (hcost : 3*((3*s+1+3*d)*(3*s+1+3*f))≤3*r+(3*s+1)*L (3*s+1+3*d) (3*s+1+3*f)) :
    GridSpan (3*s+1+3*d) (3*s+1+3*f) c r :=
  grid_of_complex (span_project_last hproj (complex_of_grid (grid_design hs D hmark hcost)))

/-- On a perfect strip the exact rank is t times the number of planes;
quadratic width here is not a numerical certificate. -/
theorem perfect_strip_design {s m : ℕ} (hs : 0<s) (D : Design (3*s+1) m) (k : ℕ) :
    let a := 3*s+1
    let b := a+6*k
    let c := a+2+12*k
    Strict a b c ∧ (a+b+c-2)*expected a b c = a*b*c ∧
      GridSpan a b c (expected a b c) := by
  intro a b c
  let n := s+1+4*k
  let r := n*a
  have ha : a=3*s+1 := rfl
  have hb : b=a+6*k := rfl
  have hc : c=a+2+12*k := rfl
  have hc' : c=3*n := by dsimp [n]; omega
  have hL : L a b+c=3*b := by unfold L; omega
  have hD : a+b+c-2=3*b := by unfold L at hL; omega
  have hR : a*b*c=(a+b+c-2)*r := by rw [hD,hc']; dsimp [r]; ring
  have hr : expected a b c=r := by
    have hp : 0<r := by exact Nat.mul_pos (by dsimp [n];omega) (by omega)
    unfold expected
    refine (ceil_eq_iff (by omega : 0<a+b+c-2) hp).2 ⟨?_,hR.le⟩
    rw [hR]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp (by decide)) (by omega)
  have hupper : c<Upper a b := by
    unfold Upper
    have hb' : b-1=(a-1)+6*k := by omega
    rw [hb',Nat.mul_add]
    have h₁ : 3*(a-1)≤(a-1)*(a-1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h₂ : 2*(6*k)≤(a-1)*(6*k) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcost : 3*(a*b)≤3*r+a*L a b := by
    apply le_of_eq
    calc
      _ = a*(3*b) := by ring
      _ = _ := by rw [←hL,hc']; dsimp [r]; ring
  refine ⟨⟨by omega,by omega,by omega,hupper⟩,by rw [hr,hR],?_⟩
  rw [hr, hc',show b=3*s+1+3*(2*k) by omega]
  exact grid_design (d:=0) (f:=2*k) hs D le_rfl (by simpa only [Nat.mul_zero,Nat.add_zero,hb,ha,
    ←Nat.mul_assoc] using hcost)

#print axioms grid_projected_design
#print axioms perfect_strip_design
end RectangularH3.ShortPencil.Steiner
