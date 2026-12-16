import FlexBounds29

/-! Put a longest derivative block first. Then no silent guard
coordinate is needed; a later short block is separated from all
earlier retained coefficients by the previous marker itself. -/
namespace RectangularH3.Four.Bins.Flex
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ}

structure Order (k l m J : ℕ) where
  σ : Equiv.Perm (Fin J)
  size : ℕ
  bounds : ∀ j : Fin J, width k l m (σ j).val ≤ size ∧ size ≤ width k l m (σ j).val+1
  lead : ∀ j : Fin J, j.val=0 → width k l m (σ j).val=size

theorem arrange (H : Flex b k l m D J) : Nonempty (Order k l m J) := by
  by_cases h : 0<J
  · let zero : Fin J := ⟨0,h⟩
    obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin J => width k l m j.val) ⟨zero,Finset.mem_univ _⟩
    refine ⟨Equiv.swap zero p,width k l m p.val,fun j => ?_,fun j hj => ?_⟩
    · refine ⟨hmax _ (Finset.mem_univ _),?_⟩
      have := H.stride (Equiv.swap zero p j).val (Equiv.swap zero p j).isLt.le
      have := (H.stride p.val p.isLt.le).2
      omega
    · rw [show j=zero from Fin.ext hj,Equiv.swap_apply_left]
  · have ex (j : Fin J) : False := h (Nat.zero_lt_of_lt j.isLt)
    exact ⟨Equiv.refl _,0,fun j => (ex j).elim,fun j => (ex j).elim⟩

namespace Order
variable (S : Order k l m J)

def edge (i : ℕ) := if h : i<J then width k l m (S.σ ⟨i,h⟩).val else 0
def sum (n : ℕ) := ∑ i ∈ Finset.range n, S.edge i
def first (b j : ℕ) := Shape.initial b l m J + S.sum j + j

theorem edge_eq (j : Fin J) : S.edge j.val=width k l m (S.σ j).val := by
  rw [edge,dif_pos j.isLt]
theorem first_zero : S.first b 0=Shape.initial b l m J := by simp [first,sum]

theorem first_step (j : Fin J) :
    S.first b (j.val+1)=S.first b j.val+width k l m (S.σ j).val+1 := by
  rw [first,first,sum,sum,Finset.sum_range_succ,S.edge_eq]
  omega

theorem first_mono : Monotone (S.first b) := by
  intro i j h
  have he : S.sum i ≤ S.sum j := Finset.sum_le_sum_of_subset
    (Finset.range_mono h)
  unfold first
  omega

variable (H : Flex b k l m D J)
include H

theorem total : S.sum J=start m l J + J := by
  unfold sum
  rw [←Fin.sum_univ_eq_sum_range,←H.prefix_sum J le_rfl,←Fin.sum_univ_eq_sum_range]
  simp only [edge_eq]
  exact Equiv.sum_comp S.σ (fun i => width k l m i.val)

theorem last : S.first b J=b+J := by
  rw [first,S.total H, H.initial_room.1]

theorem marker_bound (j : Fin J) : S.first b j.val+width k l m (S.σ j).val<m := by
  have he := S.first_mono (b:=b) (show j.val+1≤J from j.isLt)
  rw [first_step,S.last H] at he
  have := H.hM
  have := H.hd
  omega

theorem in_room (j : Fin J) :
    width k l m J ≤ Shape.initial b l m J + width k l m (S.σ j).val := by
  have := H.initial_room.2.2
  have := H.stride J le_rfl
  have := H.stride (S.σ j).val (S.σ j).isLt.le
  omega

#print axioms total
#print axioms marker_bound
end Order
#print axioms arrange
end
end RectangularH3.Four.Bins.Flex
