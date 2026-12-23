import WidthOddSeamGrid1225
import PencilWideGate
namespace RectangularH3.WidthStep
open scoped Nat

theorem expected_seam_even_product1442 {a b r:ℕ}(ha:4≤a)(hab:a≤b)
    (hr:a*b=2*r) : expected a b (L a b)=r := by
  have hL : 0<L a b := by unfold L;omega
  have hD : a+b+L a b-2=2*L a b := by unfold L;omega
  have hP : 0<a*b := Nat.mul_pos (by omega) (by omega)
  have hrp : 0<r := by omega
  change a*b*L a b ⌈/⌉ (a+b+L a b-2)=r
  rw [hD,ceil_eq_iff (by omega : 0<2*L a b) hrp]
  have hm : a*b*L a b=(2*L a b)*r := by rw [hr];ring
  rw [hm]
  exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (by omega),le_rfl⟩

/-- The seam with an even first edge uses the exact original
pencil gate after permuting the third factor. -/
theorem grid_even_first_seam1442 {a b:ℕ}(ha:4≤a)(hab:a≤b)(he:a%2=0) :
    GridSpan a b (L a b) (expected a b (L a b)) := by
  let r:=(a/2)*b
  have hMul : a*b=2*r := by
    rw [show 2*r=(2*(a/2))*b by dsimp[r];ring]
    rw [show 2*(a/2)=a by omega]
  rw [expected_seam_even_product1442 ha hab hMul]
  apply Boundary.Matching.swap_first
  apply Boundary.Matching.swap_last
  apply ShortPencil.Wide.grid_gate
  apply ShortPencil.Wide.gate_iff.mpr
  refine ⟨by unfold L;omega,by omega,he,b,by omega,le_rfl,by dsimp[r];omega,?_⟩
  calc
    2*(b*L a b)=b*(2*L a b) := by ring
    _=b*(a+L b (L a b)) := by congr 1;unfold L;omega
    _=a*b+b*L b (L a b) := by ring
    _≤2*r+b*L b (L a b) := by simp [hMul]

/-- The seam with an even second edge uses the same physical
pencil gate with that second edge as the two-plane slicing axis. -/
theorem grid_even_second_seam1442 {a b:ℕ}(ha:4≤a)(hab:a≤b)(he:b%2=0) :
    GridSpan a b (L a b) (expected a b (L a b)) := by
  let r:=a*(b/2)
  have hMul : a*b=2*r := by
    rw [show 2*r=a*(2*(b/2)) by dsimp[r];ring]
    rw [show 2*(b/2)=b by omega]
  rw [expected_seam_even_product1442 ha hab hMul]
  apply Boundary.Matching.swap_last
  apply ShortPencil.Wide.grid_gate
  apply ShortPencil.Wide.gate_iff.mpr
  refine ⟨by unfold L;omega,by omega,he,a,by omega,le_rfl,by dsimp[r];rw [Nat.mul_comm],?_⟩
  calc
    2*(a*L a b)=a*(2*L a b) := by ring
    _=a*(b+L a (L a b)) := by congr 1;unfold L;omega
    _=a*b+a*L a (L a b) := by ring
    _≤2*r+a*L a (L a b) := by simp [hMul]

/-- The entire c=L seam, using the prior odd seam result and
two literal base witnesses only for the small odd first edges. -/
theorem grid_seam_all1442 {a b:ℕ}(ha:4≤a)(hab:a≤b) :
    GridSpan a b (L a b) (expected a b (L a b)) := by
  by_cases he:a%2=0
  · exact grid_even_first_seam1442 ha hab he
  by_cases he':b%2=0
  · exact grid_even_second_seam1442 ha hab he'
  have hao:a%2=1:=by omega
  have hbo:b%2=1:=by omega
  by_cases h9:9≤a
  · exact grid_odd_seam_width1225 h9 hab hao hbo
  have hBase : GridSpan a a (a+(a-2)) (expected a a (a+(a-2))) := by
    have hA:a=5∨a=7:=by omega
    rcases hA with rfl|rfl <;> apply ShortPencil.Wide.certified_grid <;> decide +kernel
  have hK : a*((a-2)^2-(a-2)^2)<a+a+(a+(a-2))-2 := by
    rw [Nat.sub_self,Nat.mul_zero]
    omega
  obtain ⟨n,hn⟩:∃ n,b=a+2*n:=⟨(b-a)/2,by omega⟩
  have hRay:=width_even_stable_ray1225 (a:=a) (b:=a) (d:=a-2)
    ha le_rfl le_rfl (by omega) hK hBase n
  rw [←hn,show b+(a-2)=L a b by unfold L;omega] at hRay
  exact hRay

#print axioms expected_seam_even_product1442
#print axioms grid_even_first_seam1442
#print axioms grid_even_second_seam1442
#print axioms grid_seam_all1442
end RectangularH3.WidthStep
