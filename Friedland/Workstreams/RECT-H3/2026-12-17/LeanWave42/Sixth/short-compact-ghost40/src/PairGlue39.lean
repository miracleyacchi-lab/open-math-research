import MatrixBlock26
import Mathlib.Tactic.Choose
import SplitRaw26

/-! Rectangular triangular elimination with an actual selected lift
of each generating column. The upper-right block is unrestricted. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix
open scoped Classical
set_option maxHeartbeats 1000000
variable {U V W X R C : Type} [Fintype W] [Fintype X] [Fintype C]

def pick (c : C) (x : ℂ) : C → ℂ := fun j => if j=c then x else 0

theorem at_pick (m : Matrix R C ℂ) (c : C) (x : ℂ) (r : R) :
    (m *ᵥ pick c x) r = m r c * x := by
  change (∑ t : C, m r t * (if t=c then x else 0)) = _
  simp [mul_ite]

theorem at_unit (m : Matrix R C ℂ) (c : C) (r : R) :
    (m *ᵥ pick c 1) r = m r c := by rw [at_pick,mul_one]

theorem supplied (er : U ⊕ V ≃ R)
    (m : Matrix R C ℂ) (l : Matrix U W ℂ) (h : Matrix V X ℂ)
    (hl : Function.Surjective l.mulVec) (hh : Function.Surjective h.mulVec)
    (lo : ∀ j, ∃ w, (∀ i, (m *ᵥ w) (er (.inl i)) = l i j) ∧
                      (∀ i, (m *ᵥ w) (er (.inr i)) = 0))
    (hi : ∀ j, ∃ w, ∀ i, (m *ᵥ w) (er (.inr i)) = h i j) :
    Function.Surjective m.mulVec := by
  intro y
  choose wl hwl using lo
  choose wh hwh using hi
  let L : Matrix C W ℂ := fun i j => wl j i
  let H : Matrix C X ℂ := fun i j => wh j i
  have al (i : U) (j : W) : (m * L) (er (.inl i)) j = l i j := (hwl j).1 i
  have az (i : V) (j : W) : (m * L) (er (.inr i)) j = 0 := (hwl j).2 i
  have ah (i : V) (j : X) : (m * H) (er (.inr i)) j = h i j := hwh j i
  obtain ⟨v,hv⟩ := hh (fun i => y (er (.inr i)))
  obtain ⟨u,hu⟩ := hl (fun i => y (er (.inl i)) - ((m * H) *ᵥ v) (er (.inl i)))
  refine ⟨(L *ᵥ u) + (H *ᵥ v), ?_⟩
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
  funext t
  obtain ⟨i,rfl⟩ := er.surjective t
  cases i with
  | inl i =>
    have he : ((m * L) *ᵥ u) (er (.inl i)) = (l *ᵥ u) i := by
      change (∑ j, (m * L) (er (.inl i)) j * u j) = ∑ j, l i j * u j
      simp only [al]
    rw [Pi.add_apply,he,hu]
    exact sub_add_cancel _ _
  | inr i =>
    have he : ((m * L) *ᵥ u) (er (.inr i)) = 0 := by
      change (∑ j, (m * L) (er (.inr i)) j * u j) = 0
      simp [az]
    have hf : ((m * H) *ᵥ v) (er (.inr i)) = (h *ᵥ v) i := by
      change (∑ j, (m * H) (er (.inr i)) j * v j) = ∑ j, h i j * v j
      simp only [ah]
    rw [Pi.add_apply,he,zero_add,hf,hv]

/- Actual owner x-column and y-column linear combinations. -/
variable {I J K T A B D : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype T]
variable [Fintype A] [Fintype B] [Fintype D]
variable (p : Par I J K T A B D → ℂ) (r s : T)

def crossVelocity (p : Par I J K T A B D → ℂ) (r s : T) :
    Col I J K T A B D → ℂ :=
  (∑ i, pick (.inl (s,.inl i)) (x p (.inl r) i)) -
  (∑ j, pick (.inl (r,.inr (.inl j))) (y p (.inl s) j))

theorem cross_formula (i : I) (j : J) (k : K) :
    (matrix p *ᵥ crossVelocity p r s) (i,j,k) =
      x p (.inl r) i * y p (.inl s) j *
        (z p (.inl s) k - z p (.inl r) k) := by
  have mvsum {H : Type} [Fintype H] (w : H → Col I J K T A B D → ℂ) :
      (matrix p *ᵥ ∑ t, w t) (i,j,k) = ∑ t, (matrix p *ᵥ w t) (i,j,k) := by
    change (∑ u, matrix p (i,j,k) u * (∑ t, w t) u) =
      ∑ t, ∑ u, matrix p (i,j,k) u * w t u
    simp only [Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [crossVelocity,mulVec_sub,Pi.sub_apply,mvsum,mvsum]
  simp only [at_pick,matrix,ite_mul,zero_mul]
  simp [mul_sub,mul_comm,mul_left_comm,mul_assoc]

#print axioms supplied
#print axioms cross_formula
end
end RectangularH3.Split26.Pair39
