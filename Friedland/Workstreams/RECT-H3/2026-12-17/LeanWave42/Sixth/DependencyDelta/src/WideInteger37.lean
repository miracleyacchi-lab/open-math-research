import WideAllScales37
import Early36Hinge

/-! Exact integer-density panes after an arbitrary number of height
steps. No congruence assumption is placed on either outside axis. -/
namespace RectangularH3.Wide29.IntegerPane
open Split26
variable {a w j k t : ℕ}

theorem two (hj : 2≤j) : Scaled (2*j) 1 j 2 (2*j) := by
  refine ⟨0,?_,?_⟩
  · rw [Nat.one_mul,Nat.one_mul,Nat.add_zero,show 2*j-j=j by omega,
      ←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  · rw [Nat.one_mul,Nat.mul_comm j 2]
    exact matrix_frame (by omega) (by rw [show 2-1=1 by decide,Nat.mul_one];omega)

theorem three (hj : 2≤j) : Scaled (2*j) 1 j 3 (2*j+1) := by
  refine ⟨0,?_,?_⟩
  · rw [Nat.one_mul,Nat.one_mul,Nat.add_zero (j*3),show 2*j-j=j by omega,
      ←Nat.mul_add,show 2*j-2+3=2*j+1 by omega]
  · rw [Nat.one_mul,Nat.mul_comm j 3]
    exact Middle36.frame_three (by omega)

private theorem taller (G : Scaled k 1 j t w)
    (hj : 2≤j) (hk : 2*j≤k) (hw : 2*j≤w) (ha : k≤a) :
    Scaled a 1 j t w := by
  have F := G.total_lift (by omega) (by omega) (by decide) (by omega)
    (by rw [Nat.one_mul];omega) (by rw [Nat.one_mul];omega) (a-k)
  rwa [Nat.one_mul,Nat.add_sub_of_le ha] at F

theorem chart (hj : 2≤j) (ha : 2*j≤a) (hw : 2*j≤w)
    (hk : k≠1) (ho : k%2=0 ∨ 2*j<a ∨ 2*j<w) :
    Charted a w 1 j k := by
  have E : Charted a w 1 j 2 := .seed hw (taller (two hj) hj le_rfl le_rfl ha)
  rcases ho with h|h
  · have F := E.mul (k/2)
    rwa [show 2*(k/2)=k by omega] at F
  have F : Charted a w 1 j 3 := by
    rcases h with h|h
    · have J := (three hj).flip (by omega) (by omega)
        (by rw [Nat.one_mul];omega) (by rw [Nat.one_mul];omega)
      exact .seed hw (taller J hj (by omega) le_rfl h)
    · exact .seed h (taller (three hj) hj le_rfl (by omega) ha)
  by_cases h : k=0
  · rw [h];exact .zero
  obtain ⟨i,n,he⟩ := coin (by decide : 0<2) (by omega : 2*(2-1)≤k)
  rw [he];exact (E.mul i).add (F.mul n)

theorem paid (hj : 2≤j) (ha : 2*j≤a) (hw : 2*j≤w)
    (hk : k≠1) (ho : k%2=0 ∨ 2*j<a ∨ 2*j<w) {T : ℕ}
    (hp : j*k≤T) (hT : (a-j)*w≤j*(a-2)+T) :
    Piece a k w T (j*k) := by
  have F := (chart hj ha hw hk ho).block (by omega) (by decide) (by omega)
    (by rw [Nat.one_mul];omega) (by simpa only [Nat.one_mul] using hT) hp
  unfold Block at F
  rwa [Nat.one_mul] at F

#print axioms two
#print axioms three
#print axioms chart
#print axioms paid
end RectangularH3.Wide29.IntegerPane
