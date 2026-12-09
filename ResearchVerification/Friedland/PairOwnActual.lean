import ResearchVerification.Friedland.PairOwnConormal
import ResearchVerification.Friedland.OddBorderWitness

/-! Connect the normalized two-plane coordinate space to the literal
three tangent arms at the actual own points. The equivalence includes
every long-arm variation, not only sampled coordinate equations. -/

namespace ResearchVerification.Friedland.PairOwnActual

open PairOwnConormal GroupedCollisionGlue EvenBorderWitness
open scoped BigOperators

variable {I U : Type} [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq U]

def ownX (t : I → ℂ) (i : I) (s : Fin 2) : ℂ :=
  if s=0 then 1 else t i

noncomputable def ownY (i : I) : Axis I U → ℂ := unit (.inl i)

theorem eval_units (F : Tensor I U) (u : Fin 2 → ℂ)
    (j k : Axis I U) :
    eval3 F u (unit j) (unit k)=∑ s,u s*F (s,j,k) := by
  rw [OddBorderWitness.eval_second]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  simp [unit,mul_ite]

theorem eval_own_left (F : Tensor I U) (t : I → ℂ) (i : I)
    (v : Axis I U → ℂ) :
    eval3 F (ownX t i) v (ownY i)=
      ∑ j,v j*(F (0,j,.inl i)+t i*F (1,j,.inl i)) := by
  rw [ownY,OddBorderWitness.eval_third,Fin.sum_univ_two]
  simp only [ownX,if_true,Fin.isValue,one_mul,show (1:Fin 2) ≠ 0 by decide,if_false]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem eval_own_right (F : Tensor I U) (t : I → ℂ) (i : I)
    (w : Axis I U → ℂ) :
    eval3 F (ownX t i) (ownY i) w=
      ∑ k,w k*(F (0,.inl i,k)+t i*F (1,.inl i,k)) := by
  rw [ownY,OddBorderWitness.eval_second,Fin.sum_univ_two]
  simp only [ownX,if_true,Fin.isValue,one_mul,show (1:Fin 2) ≠ 0 by decide,if_false]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The actual normalized conormal equations are exactly the
previously proved coordinate normal-form conditions. -/
theorem conditions_iff (t : I → ℂ) (F : Tensor I U) :
    Conditions t F ↔ Conormal (ownX t) (ownY (U:=U)) ownY F := by
  constructor
  · rintro ⟨hd,hrow,hcol⟩
    refine ⟨?_,?_,?_⟩
    · intro i u
      rw [ownY,eval_units]
      simp [hd]
    · intro i v
      rw [eval_own_left]
      simp [hcol]
    · intro i w
      rw [eval_own_right]
      simp [hrow]
  · rintro ⟨hrad,hleft,hright⟩
    refine ⟨?_,?_,?_⟩
    · intro i s
      have H := hrad i (unit s)
      rw [ownY,eval_units] at H
      simpa [unit,ite_mul] using H
    · intro i k
      have H := hright i (unit k)
      rw [eval_own_right] at H
      simpa [unit,ite_mul] using H
    · intro j i
      have H := hleft i (unit j)
      rw [eval_own_left] at H
      simpa [unit,ite_mul] using H

#print axioms conditions_iff

end ResearchVerification.Friedland.PairOwnActual
