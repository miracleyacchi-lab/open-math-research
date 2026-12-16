import DoubleSelector31
import DoubleBreak31

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
open scoped Nat

/-- Necessary budget at *every* orientation of the Wave31 mixed test,
including its nominally unused component when one multiplicity is zero.
In the odd case the first component must be a triple. -/
theorem mixed_barrier {a b c r : ℕ} (h : Mixed31 a b c r) :
    (c%2=0 ∧ 2*(a*b)≤2*r+a*L a b) ∨ 3*(a*b)≤3*r+a*L a b := by
  have H {z : ℕ} (h : tryHead31 a b c r z) :
      (c%2=0 ∧ 2*(a*b)≤2*r+a*L a b) ∨ 3*(a*b)≤3*r+a*L a b := by
    unfold tryHead31 at h
    dsimp only at h
    obtain ⟨_,_,_,_,h⟩ := h
    rcases h with h|h|h
    · obtain ⟨_,hp,hc,he,_⟩ := h
      exact .inl ⟨by omega,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)⟩
    · obtain ⟨_,hp,hc,_⟩ := h
      exact .inr (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _))
    · obtain ⟨_,hp,hc,_⟩ := h
      exact .inr (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _))
  exact Or.elim h H H

theorem fails31 {a b c r : ℕ} (hr : r=expected a b c) (hodd : c%2=1)
    (H : 3*r+a*L a b<3*(a*b)) (H' : 2*r+a*L a c<2*(a*c))
    (H'' : 2*r+b*L b c<2*(b*c)) : ¬Certified31 a b c := by
  subst r
  rintro (h|h|h|h|h)
  · rcases h with h|h|h
    · exact (not_le_of_gt H) (prior_cost h)
    · have := prior_cost h;omega
    · have := prior_cost h;omega
  · obtain ⟨_,_,q,_,hqa,hcost,_⟩ := long_iff31.mp h
    exact (not_le_of_gt H) (hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hqa) _))
  · rcases mixed_barrier h with h|h <;> omega
  · rcases mixed_barrier h with h|h <;> omega
  · rcases mixed_barrier h with h|h <;> omega

theorem perfect_core {a b c k : ℕ} (ha : a=6*k+5) (hb : b=16*k+16) (hc : c=26*k+21) :
    4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
    a*b=(2*k+2)*(L a b+c) ∧ expected a b c=(2*k+2)*c ∧ ¬Certified31 a b c := by
  have hL : L a b=22*k+19 := by unfold L;omega
  have he : a*b=(2*k+2)*(L a b+c) := by rw [hL,ha,hb,hc];ring
  have heq : a*b*c=(a+b+c-2)*((2*k+2)*c) := by
    rw [he,show a+b+c-2=L a b+c by omega];ring
  have hd : 0<a+b+c-2 := by omega
  have hr : expected a b c=(2*k+2)*c := by
    unfold expected
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hd).mpr heq.le
    · apply Nat.le_of_mul_le_mul_left _ hd
      rw [←heq]
      exact (ceilDiv_le_iff_le_mul hd).mp le_rfl
  have hu : (a-1)*(b-1)=c+96*k^2+128*k+39 := by
    rw [show a-1=6*k+4 by omega,show b-1=16*k+15 by omega,hc];ring
  refine ⟨by omega,by omega,by omega,by omega,by omega,he,hr,
    fails31 hr.symm (by omega) ?_ ?_ ?_⟩
  · have e : 3*(a*b)=3*((2*k+2)*c)+a*L a b+22*k+19 := by
      rw [hL,ha,hb,hc];ring
    omega
  · have e : 2*(a*c)=2*((2*k+2)*c)+a*L a c+16*k^2+20*k+6 := by
      rw [show L a c=32*k+24 by unfold L;omega,ha,hc];ring
    omega
  · have e : 2*(b*c)=2*((2*k+2)*c)+b*L b c+56*k^2+84*k+28 := by
      rw [show L b c=42*k+35 by unfold L;omega,hb,hc];ring
    omega

#print axioms mixed_barrier
#print axioms fails31
#print axioms perfect_core
end RectangularH3.ShortPencil.Steiner.Directed.Shear
