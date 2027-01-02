import U2AllRows78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Global78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases) (v:Fin n → ℂ)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

def localSpace :=
  span ℂ (Set.range (gathered D u Y Z E W v i h hp)) ⊔
    span ℂ (Set.range (bulkRows (py Y E i) (pz E i Z)))

theorem local_le (ha:3≤a) (adr:Addresses u E i hp) :
    let R:=D.rebase u Y
    (localSpace D u R Z E W v i h hp).map (includeAt (instanceTable a b t) z i) ≤ firstSpan D u R Z E W v := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact all_rows D u Y Z E W v i h hp ha adr j
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact tail_rows D u _ Z E W v i j

def Spans :=
  ∀ j:Fin a, ∃ (h:(site (instanceTable a b t) z j.val).Ok) (hp:(site (instanceTable a b t) z j.val).P≤((instanceTable a b t)).M j.val),
    Addresses u E j hp ∧ localSpace D u Y Z E W v j h hp=⊤

theorem start_top (ha:3≤a) (sp:Spans D u (D.rebase u Y) Z E W v) :
    firstSpan D u (D.rebase u Y) Z E W v=⊤ := by
  apply all_tags
  intro i
  obtain ⟨h,hp,adr,t⟩:=sp i
  exact inside _ t (all_rows D u Y Z E W v i h hp ha adr) (tail_rows D u _ Z E W v i)

theorem restore_full (ha:3≤a) (run:D.Routed u (D.rebase u Y) E W)
    (sp:Spans D u (D.rebase u Y) Z E W v) :
    Full D u (D.rebase u Y) Z E W v :=
  recover D u _ Z E W v ha run (start_top D u Y Z E W v ha sp)

#print axioms local_le
#print axioms start_top
#print axioms restore_full
end Global78
end
end RectangularH3.U2Jan.High77
