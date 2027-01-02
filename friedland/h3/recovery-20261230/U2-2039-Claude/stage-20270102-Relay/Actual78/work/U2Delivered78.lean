import U2MoveRows78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2300000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Global78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly T a b z U) (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets T a b c n z) (W:D.Bases) (v:Fin n → ℂ)

def dropAt (j:Fin a) (r:Fin n) (y:C (site T z j.val).K) :=
  includeAt T z j (tensor y ((E j).pair.right.projection Z (Z r)))

theorem send_to (j:Fin a) (r:Fin n) (φ:C m →ₗ[ℂ] C b) (s v w:C m) (x:Fin m) :
    eval54 ((toReceiver Y Z E j r).comp φ) s v w x=
      dropAt Z E j r (eval54 ((Pic E Y j).comp φ) s v w x) := by
  let L:=(includeAt T z j).comp (slice ((E j).pair.right.projection Z (Z r)))
  exact send54 L ((Pic E Y j).comp φ) s v w x

theorem arrived_A (j:Fin a) (x:Fin (T.M j.val)) (l:Fin (T.d j.val)) (h:fast T z j x l=false) :
    dropAt Z E j (u ⟨j,x⟩) (eval54 ((Pic E Y j).comp (D.f j).φ)
      ((D.S j).vary 0) (readGroup u v j) (W j l) x) ∈ firstSpan D u Y Z E W v := by
  apply Submodule.subset_span
  refine ⟨.inr ⟨j,x,l⟩,?_⟩
  change (changeRow D u Y Z E W v j x l).initial 0=_
  have s:(changeRow D u Y Z E W v j x l).fast=false:=h
  rw [Row54.initial,s,if_neg (by decide)]
  exact (zero_add _).trans (send_to Y Z E j (u ⟨j,x⟩) (D.f j).φ _ _ _ x)

theorem arrived_B (j:Fin a) (x:Fin (T.M j.val)) (l:Fin (T.d j.val))
    (i:Fin a) (e:next59 j=i) (h:fast T z j x l=true) :
    dropAt Z E i (u ⟨j,x⟩) (eval54 ((Pic E Y i).comp (D.f j).φ)
      ((D.S j).vary 0) (speed (D.S j).p 1) (W j l) x) ∈ firstSpan D u Y Z E W v := by
  subst i
  apply Submodule.subset_span
  refine ⟨.inr ⟨j,x,l⟩,?_⟩
  change (changeRow D u Y Z E W v j x l).initial 0=_
  have s:(changeRow D u Y Z E W v j x l).fast=true:=h
  rw [Row54.initial,s,if_pos rfl]
  exact send_to Y Z E _ _ _ _ _ _ _

#print axioms arrived_A
#print axioms arrived_B
end Global78
end
end RectangularH3.U2Jan.High77
