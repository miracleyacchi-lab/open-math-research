import U2Relax78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2800000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open Compact (B)
open Assembly
variable (u:Idx (instanceTable a b t) a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
   (D:Assembly (instanceTable a b t) a b z (blocks u V.A))
   (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z)
   (g:∀ i:Fin a,C (((instanceTable a b t)).K i.val) ≃ₗ[ℂ] C (((instanceTable a b t)).K i.val))

open Global78 Open78
namespace Glue78.Relax
variable (W:D.Bases)

def Realized :=
  ∃ (F:Family78 (instanceTable a b t) a b) (pr:Admissible D F) (Z:Matrix (Fin n) (Fin c) ℂ) (v:Fin n → ℂ),
    let D':=renewed D F pr
    let Y':=D'.rebase u V.A
    Regular Z ∧ D'.Large ∧ D'.S=D.S ∧ blocks u Y'=blocks u V.A ∧
    (∀ i w,w∈(D'.f i).W ↔ weighted u Y' i w∈blocks u Y' (next59 i)) ∧
    Charts78 u V x Y' E ∧ D'.Routed u Y' E W ∧
    Spans D' u Y' Z E W v ∧ Global78.Full D' u Y' Z E W v

theorem simultaneous78 (ha:3≤a) (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (slots:SlotsOf (instanceTable a b t) a n u) (lg:D.Large) (eq:Y=D.rebase u V.A)
    (cs:Charts78 u V x Y E) (run:D.Routed u Y E W)
    (each:Each D u V.A E W) : Realized u V x D E W := by
  obtain ⟨F,pr,sep⟩:=glue D u V.A E W each
  let D':=renewed D F pr
  let Y':=D'.rebase u V.A
  obtain ⟨cs',_⟩:=same_chart u V x Y Y' E reg slots (by rw [eq,D.blocks_eq]) (D'.blocks_eq _ _) cs
  have ker (j:Fin a) : LinearMap.ker (Pic E Y' j)=blocks u V.A (killedGroup j):=by
    obtain ⟨_,_,_,_,k⟩:=cs' j
    exact k
  have run' := renewed_routes D u Y E W F pr ha test run V.A ker
  obtain ⟨Z,v,rz,sp⟩:=together D' u Y' E W sep
  exact ⟨F,pr,Z,v,rz,large D F pr lg,rfl,D'.blocks_eq _ _,D'.exact_intersection _ _,
    cs',run',sp,restore_full D' u V.A Z E W v ha run' sp⟩

#print axioms simultaneous78
end Glue78.Relax
end
end RectangularH3.U2Jan.High77
