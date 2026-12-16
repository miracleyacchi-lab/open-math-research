import CenteredCauchy
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

abbrev RC (T U : Type*) := (Fin 2 × T) ⊕ U
private def unit (p q : RC T U) : ℂ := if q=p then 1 else 0
def rectY (j p : RC T U) : ℂ :=
  match j with
  | .inl (d,i) => if d=0 then unit (.inl (0,i)) p + unit (.inl (1,i)) p else unit j p
  | .inr _ => unit j p
def rectRel (j : Option (RC T U)) (p : RC T U) : ℂ :=
  j.elim (-(∑ k, rectY k p)) (fun k => rectY k p)
def rectVoice (j : Option (RC T U)) : ℂ :=
  j.elim 0 (fun p => p.elim (fun x => if x.1=0 then 1 else 0) (fun _ => 0))
def rdot (g f : RC T U → ℂ) : ℂ := ∑ p, g p * f p

private theorem dot_unit (p : RC T U) (f : RC T U → ℂ) :
    rdot (unit p) f = f p := by
  classical
  simp [rdot,unit,ite_mul]

private theorem clear_pair (lam f : RC T U → ℂ) (hlam : Function.Injective lam) (i : T)
    (h0 : rdot (rectY (.inl (0,i))) f=0)
    (h1 : rdot (fun p => lam p * rectY (.inl (0,i)) p) f=0) :
    f (.inl (0,i))=0 ∧ f (.inl (1,i))=0 := by
  have hz : f (.inl (0,i)) + f (.inl (1,i))=0 := by
    simpa [rdot,rectY,unit,add_mul,ite_mul,Finset.sum_add_distrib] using h0
  have hl : lam (.inl (0,i)) * f (.inl (0,i)) +
      lam (.inl (1,i)) * f (.inl (1,i))=0 := by
    simpa [rdot,rectY,unit,mul_add,add_mul,mul_assoc,mul_ite,ite_mul,
      Finset.sum_add_distrib] using h1
  apply pair_kernel _ hz hl
  intro H
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (Sum.inl.inj (hlam H)))

theorem rectangular_mark_kernel
    (s : Option (RC T U) → ℂ) (hs : Function.Injective s) (lam f : RC T U → ℂ)
    (hlam : Function.Injective lam) (hcard : Fintype.card U ≤ Fintype.card T)
    (h0 : ∀ i, rdot (rectY (.inl (0,i))) f=0)
    (h1 : ∀ i, rdot (fun p => lam p * rectY (.inl (0,i)) p) f=0)
    (hD : ∀ i, ∑ j, ((rectVoice j - rectVoice (U:=U) (some (.inl (0,i)))) /
        (s j - s (some (.inl (0,i))))) * rdot (rectRel j) f = 0) : f=0 := by
  classical
  have hp (i : T) := clear_pair lam f hlam i (h0 i) (h1 i)
  have hleft (p : Fin 2 × T) : rdot (rectRel (some (.inl p))) f = 0 := by
    rcases p with ⟨d,i⟩
    fin_cases d
    · exact h0 i
    · change rdot (unit (.inl (1,i))) f = 0
      rw [dot_unit]
      exact (hp i).2
  have hright (p : U) : rdot (rectRel (some (.inr p))) f = f (.inr p) :=
    dot_unit (.inr p) f
  have hnone : rdot (rectRel none) f = -(∑ p : U, f (.inr p)) := by
    simp only [rectRel,Option.elim_none,rdot,neg_mul,Finset.sum_neg_distrib]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    change -(∑ j : RC T U, rdot (rectRel (some j)) f) = _
    simp [Fintype.sum_sum_type,hleft,hright]
  have H (i : T) :
      ∑ j : U, f (.inr j) *
        ((s (some (.inr j))-s (some (.inl (0,i))))⁻¹ -
          (s none-s (some (.inl (0,i))))⁻¹) = 0 := by
    have hd := hD i
    simp only [Fintype.sum_option, Fintype.sum_sum_type, hleft, hright, hnone,
      rectVoice,Option.elim_none,Option.elim_some,Sum.elim_inl,Sum.elim_inr,
      if_true,mul_zero,Finset.sum_const_zero,zero_add,zero_sub,
      neg_div,one_div,neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib] at hd
    simp only [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show (∑ j : U, f (.inr j) * (s (some (.inr j)) - s (some (.inl (0,i))))⁻¹) =
        (∑ j : U, (s (some (.inr j)) - s (some (.inl (0,i))))⁻¹ * f (.inr j)) by
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _), mul_comm (∑ j : U, f (.inr j))]
    linear_combination -hd
  have hz := centered_cauchy_kernel
    (fun j : U => s (some (.inr j))) (fun i : T => s (some (.inl (0,i)))) (s none)
    (fun i j h => Sum.inr.inj (Option.some.inj (hs h)))
    (fun i j h => congrArg Prod.snd (Sum.inl.inj (Option.some.inj (hs h))))
    (fun i j h => by cases (Option.some.inj (hs h)))
    (fun i h => by cases hs h) (fun i h => by cases hs h) hcard (fun j => f (.inr j)) H
  funext p
  rcases p with ⟨d,i⟩ | j
  · fin_cases d
    · exact (hp i).1
    · exact (hp i).2
  · exact hz j

#print axioms rectangular_mark_kernel
end
end RectangularH3.OneSided
