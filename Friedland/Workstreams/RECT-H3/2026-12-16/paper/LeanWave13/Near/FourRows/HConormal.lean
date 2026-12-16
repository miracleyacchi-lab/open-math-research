import GConormal
import HQuotient

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {P A C : Type*} [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

theorem h_conormal (F : Probes ℂ A (P → ℂ) C)
    {g0 g1 h0 h1 : A} (I : P → C) (Z : Option P → C)
    (lam : P → ℂ) (s : Option P → ℂ) (hs : Function.Injective s)
    (v : SharedVar P → ℂ) (color : P → Fin 2)
    (hk : HKills color s v) (hspan : Submodule.span ℂ (Set.range (sharedRel v)) = ⊤)
    (aI : Annihilates F (fun p => g1+lam p • g0) pAxis I)
    (aJ : Annihilates F (fun j => h0+s j • h1+sharedV v j • g0) (sharedRel v) Z)
    (gzero : ∀ y z, F g0 y z=0)
    (π : C →ₗ[ℂ] (Fin 2 → ℂ)) (S : (Fin 2 → ℂ) →ₗ[ℂ] C)
    (hS : Function.RightInverse S π)
    (hz : π.ker ≤ Submodule.span ℂ (Set.range Z))
    (hI : ∀ p, π (I p) = pAxis (color p)) :
    (∀ y z, F h0 y z = 0) ∧ (∀ y z, F h1 y z = 0) := by
  have aJ' := erase_voice F aJ gzero
  have qp := plane_pivot_quotient F hs aJ' hspan π S hS hz
  let hvec (u : Fin 2) := if u=0 then h0 else h1
  let f : HCols P → ℂ := fun (u,p,d) => F (hvec u) (pAxis p) (S (pAxis d))
  have hf : f=0 := by
    apply hk f
    · intro p u
      have H := qp (pAxis p) (I p)
      rw [hI p] at H
      fin_cases u
      · exact H.2.symm.trans (aI.armA p h0)
      · exact H.1.symm.trans (aI.armA p h1)
    · intro j d
      have H := aJ'.armC j (S (pAxis d))
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul] at H
      rw [swap_apply F h0,swap_apply F h1] at H
      exact H
  have hfull (u : Fin 2) (y : P → ℂ) (z : C) :
      F (hvec u) y z=0 := by
    have hw : F (hvec u) y z = F (hvec u) y (S (π z)) := by
      fin_cases u
      · exact (qp y z).2
      · exact (qp y z).1
    have hb (d : Fin 2) : F (hvec u) y (S (pAxis d)) = 0 := by
      rw [swap_apply]
      apply Finset.sum_eq_zero
      intro p _
      change y p * f (u,p,d) = 0
      rw [hf]
      exact mul_zero _
    rw [hw,p_expand (π z)]
    simp [map_smul,hb]
  exact ⟨hfull 0,hfull 1⟩

#print axioms h_conormal
end
end RectangularH3.OneSided
