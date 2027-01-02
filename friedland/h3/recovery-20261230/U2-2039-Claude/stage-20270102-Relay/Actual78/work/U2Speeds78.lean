import U2OpenSpan78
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

def setSpeed {R:Type} (A:Local R B) (s:Fin B.P → R) : Local R B :=
  {A with M:={A.M with v:=s}}

def sufficesAt :=
  ∃ (s:Fin (site (instanceTable a b t) z i.val).P → ℂ) (Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l),
    Covers h (setSpeed (D.localData u Y E W 0 i h hp) s) (py Y E i) Z

abbrev input (n b c:ℕ) (a:Params n b c → ℂ) :=
  Physical.read a (Physical.universal n b c)

def withSpeed :=
  let F:=Physical.universal n b c
  setSpeed (fixed (σ:=Params n b c) (D.localData u Y E W 0 i h hp))
    (fun j=>F.v (u ⟨i,Fin.castLE hp j⟩))

theorem evalSpeed (x:Params n b c → ℂ) :
    (withSpeed D u Y E W i h hp).ev x=D.localData u Y E W (input n b c x).v i h hp := by
  unfold withSpeed setSpeed Local.ev atX atU evD
  simp only [fixed,MvPolynomial.eval_C]
  rfl

theorem evalProj (x:Params n b c → ℂ) :
    atU ((E i).pair.right.imageRows (Physical.universal n b c).Z) x=pz E i (input n b c x).Z := by
  exact congrArg (fun M:Matrix _ _ ℂ=>fun j=>M j)
    ((E i).pair.right.ev_image x (Physical.universal n b c).Z)

theorem speed_inj (x:Params n b c → ℂ) : Function.Injective ((withSpeed D u Y E W i h hp).ev x).M.s := by
  rw [evalSpeed]
  apply slope_subset
  have e:(D.S i).p=(site (instanceTable a b t) z i.val).p:=(D.sites i).1
  have flag:=h.flag
  unfold Site.P
  omega

#print axioms evalSpeed
#print axioms evalProj
#print axioms speed_inj
end Open78
end
end RectangularH3.U2Jan.High77
