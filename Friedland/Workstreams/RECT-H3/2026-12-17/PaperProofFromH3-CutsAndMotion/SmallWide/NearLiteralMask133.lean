import NearTokenFiber133
import NearDonor131
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Realize the chosen token subsets at actual receiver evaluations.
Each derivative appears once, and the ordinary row of each packet
label is reserved at both receivers. -/
namespace RectangularH3.SmallWide.Near133
open RectangularH3.Packet RectangularH3.SmallWide.Near131
open Finset
open scoped BigOperators
noncomputable section

variable {p d : ℕ}

def selected {p d : ℕ} (hp : d ≤ p) (S : Finset (Fin d)) (v : Fin (p+1)) :
    Finset (Fin (p+1)) :=
  (Finset.univ.filter (fun t => token hp (v,t) ∈ S)).map (packetPick97 hp v)

def physicalMiddle {p d : ℕ} (hp : d ≤ p) (S : Finset (Fin d)) (v : Fin (p+1)) :
    Finset (Fin (p+1)) := insert v (selected hp S v)

theorem selected_exact (hp : d ≤ p) (S : Finset (Fin d)) (v j : Fin (p+1)) :
    j ∈ selected hp S v ↔
      ∃ t : Fin d, packetPick97 hp v t = j ∧ token hp (v,t) ∈ S := by
  simp only [selected,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  exact exists_congr (fun _ => and_comm)

theorem selected_no_own (hp : d ≤ p) (S : Finset (Fin d)) (v : Fin (p+1)) :
    v ∉ selected hp S v := by
  intro hv
  obtain ⟨t,ht,_⟩ := (selected_exact hp S v v).mp hv
  exact (Fin.succAbove_ne v (Fin.castLE hp t)) ht

theorem physical_middle_count (hp : d ≤ p) (S : Finset (Fin d)) (v : Fin (p+1)) :
    (physicalMiddle hp S v).card = 1+(selected hp S v).card := by
  rw [physicalMiddle,Finset.card_insert_of_notMem (selected_no_own hp S v),Nat.add_comm]

theorem physical_middle_bound (hp : d ≤ p) (S : Finset (Fin d)) (v : Fin (p+1)) :
    (physicalMiddle hp S v).card ≤ d+1 := by
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin d)))
     (fun t => token hp (v,t) ∈ S)
  simp only [Finset.card_univ,Fintype.card_fin] at h
  rw [physical_middle_count,selected,Finset.card_map]
  omega

/-- The actual selected derivative is the required earliest-pivot arm
and carries its original min-index token. -/
theorem physical_choice_and_color (hp : d ≤ p) (S : Finset (Fin d))
    (v j : Fin (p+1)) (hm : j ∈ physicalMiddle hp S v) (hne : j ≠ v) :
    chooses d v.val j.val ∧ ∀ t : Fin d, t.val = min v.val j.val → t ∈ S := by
  have hj := (Finset.mem_insert.mp hm).resolve_left hne
  obtain ⟨u,hu,hw⟩ := (selected_exact hp S v j).mp hj
  refine ⟨(earliest_iff_chooses131 hp v j).mp ⟨u,hu⟩,?_⟩
  intro t ht
  have he : t = token hp (v,u) := by
    apply Fin.ext
    change t.val = min v.val (packetPick97 hp v u).val
    rw [hu]
    exact ht
  rw [he]
  exact hw

/-- Double counting, not a supplied mask count: every selected token
is charged once for each actual earliest-pivot row that it controls. -/
theorem sum_selected_exact (hp : d ≤ p) (S : Finset (Fin d)) :
    (∑ v, (selected hp S v).card) = ∑ i ∈ S, tokenWeight d (p+1) i.val := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Occ p d)) S (token hp)
  calc
    (∑ v, (selected hp S v).card) =
      ((Finset.univ : Finset (Occ p d)).filter (fun w => token hp w ∈ S)).card := by
        simp only [selected,Finset.card_eq_sum_ones,Finset.sum_map,Finset.sum_filter]
        rw [Fintype.sum_prod_type]
    _ = ∑ i ∈ S, (tokFiber hp i).card := h.symm
    _ = ∑ i ∈ S, tokenWeight d (p+1) i.val := by
      exact Finset.sum_congr rfl fun i _ => token_fibre_exact hp i

theorem sum_middle_exact (hp : d ≤ p) (S : Finset (Fin d)) :
    (∑ v, (physicalMiddle hp S v).card) =
      p+1 + ∑ i ∈ S, tokenWeight d (p+1) i.val := by
  simp only [physical_middle_count,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one,sum_selected_exact]

theorem paired_middle_conservation (hd : 0 < d) (hp : d ≤ p) (S : Finset (Fin d)) :
    (∑ v, (physicalMiddle hp S v).card) +
      (∑ v, (physicalMiddle hp Sᶜ v).card) = 2*(p+1)+(p+1)*d := by
  have h := Finset.sum_add_sum_compl S (fun i : Fin d => tokenWeight d (p+1) i.val)
  rw [tokenWeight_sum hd (by omega : d < p+1)] at h
  rw [sum_middle_exact,sum_middle_exact]
  omega

#print axioms physical_choice_and_color
#print axioms physical_middle_bound
#print axioms sum_selected_exact
#print axioms paired_middle_conservation
end
end RectangularH3.SmallWide.Near133
