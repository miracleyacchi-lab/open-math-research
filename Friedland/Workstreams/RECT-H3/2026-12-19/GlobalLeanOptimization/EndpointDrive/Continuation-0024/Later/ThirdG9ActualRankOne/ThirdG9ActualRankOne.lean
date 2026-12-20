import Mathlib.Algebra.Polynomial.Roots
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9
open Polynomial

/-- At distinct raw Vandermonde nodes, a nonzero rank-one factor cannot
vanish at all retained radial marks. Owner marks are zeros of both
factors, so they count twice in the root budget. The retained roster
may omit the single G2 bridge label. -/
theorem actual_rank_one_retained_radial_nonzero {K I : Type*} [Field K] [Fintype I]
    (P Q : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (x y : I → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (owners : Finset I)
    (ho : ∀ i ∈ owners, P.eval (x i) = 0 ∧ Q.eval (y i) = 0)
    (hc : P.natDegree + Q.natDegree < Fintype.card I + owners.card) :
    ∃ i, P.eval (x i) * Q.eval (y i) ≠ 0 := by
  classical
  by_contra! hz
  let A := Finset.univ.filter (fun i => P.eval (x i)=0)
  let B := Finset.univ.filter (fun i => Q.eval (y i)=0)
  have hi : owners ⊆ A ∩ B := by
    intro i h
    have h0 := ho i h
    simp [A,B,h0]
  have hu : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    have he := mul_eq_zero.mp (hz i)
    simpa [A,B] using he
  have roots_bound (T : K[X]) (hT : T ≠ 0) (k : I → K)
      (hk : Function.Injective k) :
      (Finset.univ.filter (fun i => T.eval (k i)=0)).card ≤ T.natDegree := by
    let S := Finset.univ.filter fun i => T.eval (k i)=0
    have hr : S.image k ⊆ T.roots.toFinset := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hT]
      exact (Finset.mem_filter.mp hi).2
    calc
      _ = (S.image k).card := (Finset.card_image_of_injective S hk).symm
      _ ≤ T.roots.toFinset.card := Finset.card_le_card hr
      _ ≤ Multiset.card T.roots := Multiset.toFinset_card_le _
      _ ≤ T.natDegree := Polynomial.card_roots' T
  have hA : A.card ≤ P.natDegree := roots_bound P hP x hx
  have hB : B.card ≤ Q.natDegree := roots_bound Q hQ y hy
  have hI := Finset.card_le_card hi
  have hU := Finset.card_union_add_card_inter A B
  rw [hu,Finset.card_univ] at hU
  omega

#print axioms actual_rank_one_retained_radial_nonzero
end RectangularH3.ThirdG9
