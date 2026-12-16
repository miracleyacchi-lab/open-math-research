import PencilTest
import PencilCauchy
import NodalContact

/-! A pencil family whose one-dimensional kernels have a full Cauchy
test. The lower bounds on the nodes merely keep all evaluations off poles. -/
namespace RectangularH3.Packing
open Nodal
noncomputable section

variable {R T : Type*} [Fintype R] [Fintype T] {n q : ℕ}

def μ (r : R) : ℂ := lamP (Fintype.equivFin R r)

def testX (r : R) (i : Fin (n+3)) : ℂ :=
  if i = 1 then 1 else μ r

theorem testX_zero (r : R) : testX r (0 : Fin (n+3)) = μ r := by simp [testX]
theorem testX_one (r : R) : testX r (1 : Fin (n+3)) = 1 := by simp [testX]
theorem testX_two (r : R) : testX r (2 : Fin (n+3)) = μ r := by
  have h1 : (2 : Fin (n+3)).val = 2 := Nat.mod_eq_of_lt (show 2 < n+3 by omega)
  have h2 : (2 : Fin (n+3)) ≠ 1 := by
    intro h
    have ht := congrArg Fin.val h
    rw [h1,Fin.val_one] at ht
    omega
  simp [testX,h2]

private theorem lamP_injective : Function.Injective (lamP (q := q)) := by
  intro x y he
  apply Fin.ext
  exact Nat.add_right_cancel (Nat.cast_injective he)

theorem pencil_witness (s : T ↪ R) (hc : Fintype.card T ≤ q+1) :
    PencilIndependent s (testX (n:=n)) q := by
  intro w hsum hzero
  let u (t : T) : ℂ := μ (s t)
  let v (j : PCol q) : ℂ := j.elim 0 lamP
  have hv : Function.Injective v := by
    rintro (i|i) (j|j) hij
    · rfl
    · exfalso
      have he : (((j.val+1 : ℕ) : ℂ)) = ((0 : ℕ) : ℂ) := by rw [Nat.cast_zero]; exact hij.symm
      exact Nat.succ_ne_zero _ (Nat.cast_injective he)
    · exfalso
      have he : (((i.val+1 : ℕ) : ℂ)) = ((0 : ℕ) : ℂ) := by rw [Nat.cast_zero]; exact hij
      exact Nat.succ_ne_zero _ (Nat.cast_injective he)
    · exact congrArg some (lamP_injective hij)
  have hu : Function.Injective u := lamP_injective.comp ((Fintype.equivFin R).injective.comp s.injective)
  have hn (t : T) (j : PCol q) : v j + u t ≠ 0 := by
    cases j with
    | none =>
      intro he
      have ht : lamP (Fintype.equivFin R (s t)) = 0 := by
        simpa only [v,Option.elim,zero_add,u,μ] using he
      have hh : ((((Fintype.equivFin R (s t)).val+1 : ℕ) : ℂ)) = ((0 : ℕ) : ℂ) := by rw [Nat.cast_zero]; exact ht
      exact Nat.succ_ne_zero _ (Nat.cast_injective hh)
    | some j =>
      intro he
      have ht : (((j.val+1)+((Fintype.equivFin R (s t)).val+1) : ℕ) : ℂ) = 0 := by
        simpa only [v,Option.elim,lamP,u,μ,Nat.cast_add] using he
      exact (by omega : (j.val+1)+((Fintype.equivFin R (s t)).val+1) ≠ 0)
        (Nat.cast_injective (show _ = ((0 : ℕ) : ℂ) by rw [Nat.cast_zero]; exact ht))
  have hdiv (t : T) (j : PCol q) :
      (u t * w t none) / (v j + u t) = if j = none then w t none else - w t j := by
    cases j with
    | none =>
      simp only [v,Option.elim,zero_add]
      exact (div_eq_iff (by simpa only [v,Option.elim,zero_add] using hn t none)).mpr (mul_comm ..)
    | some j =>
      simp only [v,Option.elim,reduceCtorEq,if_false]
      apply (div_eq_iff (hn t (some j))).mpr
      have hh := hzero t j
      rw [testX_zero,testX_one,testX_two,mul_one] at hh
      have ht := eq_neg_of_add_eq_zero_right hh
      calc
        _ = -((u t+lamP j)*w t (some j)) := ht
        _ = _ := by change _ = -w t (some j)*(lamP j+u t); ring
  have hw (j : PCol q) : ∑ t, (u t*w t none)/(v j+u t) = 0 := by
    simp only [hdiv]
    cases j <;> simp [hsum,Finset.sum_neg_distrib]
  have hz := cauchy_kernel u v hu hv hn (by simpa [PCol] using hc) _ hw
  have hs (t : T) : w t none = 0 := (mul_eq_zero.mp (hz t)).resolve_left
    (by simpa only [v,Option.elim,zero_add] using hn t none)
  intro t j
  cases j with
  | none => exact hs t
  | some j =>
    have hh := hzero t j
    rw [testX_zero,testX_one,testX_two,hs,mul_zero,add_zero,mul_one] at hh
    exact (mul_eq_zero.mp hh).resolve_left
      (by simpa only [v,Option.elim,add_comm, u] using hn t (some j))

end
#print axioms pencil_witness
end RectangularH3.Packing
