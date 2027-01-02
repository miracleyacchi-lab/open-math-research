import U2Speeds78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2900000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Open78
variable {σ ι:Type} {q:ℕ} {B:Site}

open Assembly Global78
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

theorem as_point (one:sufficesAt D u Y E W i h hp) :
    ∃ x:Params n b c → ℂ,Covers h ((withSpeed D u Y E W i h hp).ev x) (py Y E i)
      (atU ((E i).pair.right.imageRows (Physical.universal n b c).Z) x) := by
  obtain ⟨s,Z,full⟩:=one
  obtain ⟨L,_,hl⟩:=(E i).pair.right.prescribe Z
  let f:Fin (site (instanceTable a b t) z i.val).P → Fin n:=fun j=>u ⟨i,Fin.castLE hp j⟩
  have inj:Function.Injective f:=by
    intro j k hj
    exact Fin.castLE_injective hp (eq_of_heq (Sigma.mk.inj (u.injective hj)).2)
  let v:=Function.extend f s (fun _=>0)
  obtain ⟨x,ex⟩:=Physical.every (⟨0,L,0,v⟩:Data n b c ℂ)
  refine ⟨x,?_⟩
  rw [evalSpeed,evalProj]
  have ez:(input n b c x).Z=L:=congrArg Data.Z ex
  have ev:(input n b c x).v=v:=congrArg Data.v ex
  have z:pz E i L=Z:=congrArg (fun M:Matrix _ _ ℂ=>fun j=>M j) hl
  have v0:firstRows hp (readGroup u v i)=s:=funext fun j=>inj.extend_apply s (fun _=>0) j
  rw [ez,ev,z]
  change Covers h (setSpeed (D.localData u Y E W 0 i h hp) (firstRows hp (readGroup u v i))) _ _
  rw [v0]
  exact full

theorem opens (one:sufficesAt D u Y E W i h hp) :
    Often fun x:Params n b c → ℂ =>
      localSpace D u Y (input n b c x).Z E W (input n b c x).v i h hp=⊤ := by
  have op:=cover_open h (withSpeed D u Y E W i h hp) (py Y E i)
    ((E i).pair.right.imageRows (Physical.universal n b c).Z)
    (speed_inj D u Y E W i h hp) (as_point D u Y E W i h hp one)
  refine op.mono ?_
  intro x hx
  rw [evalSpeed,evalProj] at hx
  exact hx

def Separate :=
  ∀ i:Fin a,∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val),Addresses u E i hp ∧ sufficesAt D u Y E W i h hp

theorem together (sep:Separate D u Y E W) :
    ∃ (Z:Matrix (Fin n) (Fin c) ℂ) (v:Fin n → ℂ), Regular Z ∧ Spans D u Y Z E W v := by
  choose ok le adr one using sep
  have op:=Often.all fun i=>opens D u Y E W i (ok i) (le i) (one i)
  obtain ⟨x,hx,_,rz⟩:=(op.both Physical.regular).get
  exact ⟨_,_,rz,fun i=>⟨ok i,le i,adr i,hx i⟩⟩

#print axioms as_point
#print axioms opens
#print axioms together
end Open78
end
end RectangularH3.U2Jan.High77
