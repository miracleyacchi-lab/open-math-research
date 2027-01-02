import U2Valid78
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

def actualSpan (τ:Unit → ℂ) (η:ℂ) :=
  span ℂ (Set.range (fun k=>(rows D u Y Z E W v k).actual τ η))

theorem rank_recovery (ha:3≤a) (run:D.Routed u Y E W) :
    ∃ (τ:Unit → ℂ) (η:ℂ), (∀ i,Function.Injective ((D.S i).vary τ)) ∧ η≠0 ∧
     finrank ℂ ↥(firstSpan D u Y Z E W v) ≤ finrank ℂ ↥(actualSpan D u Y Z E W v τ η) := by
  obtain ⟨τ,η,inj,ne,rank⟩:=restore54 (fun _:Unit=>rows D u Y Z E W v) 0
    (fun _=>all_valid D u Y Z E W v ha run) (Often.all fun i=>(D.S i).distinct)
  exact ⟨τ,η,inj,ne,rank ()⟩

def Full :=
  ∃ (τ:Unit → ℂ) (η:ℂ), (∀ i,Function.Injective ((D.S i).vary τ)) ∧ η≠0 ∧
    actualSpan D u Y Z E W v τ η=⊤

theorem recover (ha:3≤a) (run:D.Routed u Y E W) (h:firstSpan D u Y Z E W v=⊤) :
    Full D u Y Z E W v := by
  obtain ⟨τ,η,inj,ne,rk⟩:=rank_recovery D u Y Z E W v ha run
  rw [h,finrank_top] at rk
  exact ⟨τ,η,inj,ne,Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) rk)⟩

#print axioms rank_recovery
#print axioms recover
end Global78
end
end RectangularH3.U2Jan.High77
