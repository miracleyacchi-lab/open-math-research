import U2Adapt78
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

theorem ready (lo:5≤a) (hi:a≤8) (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (cs:Charts78 u V x Y E) :
    Ready (T:=(instanceTable a b t)) (U:=blocks u V.A) (Pic E Y) := by
  intro j
  have ha:3≤a:=by omega
  obtain ⟨_,_,_,q,ker⟩:=cs (next59 j)
  have eq:=prev_target ha (next59 j)
  rw [(cycle59 ha j).1] at eq
  rw [←eq] at ker
  refine ⟨onto_block _ q.1 _ ?_,ker⟩
  rw [ker]
  apply sum_rows u V.A reg j (B j) (Ne.symm (Compact.routes lo hi j).2.2.1)
  have key (i:Fin a) : ((instanceTable a b t)).K i.val=b-((instanceTable a b t)).M (Compact.A i).val := by
    have s1:=Exact73.forwardM (b:=b) (t:=t) i 1
    have s2:=Exact73.forwardM (b:=b) (t:=t) (next59 i) 0
    exact congrArg (fun n=>b-n) (s1.trans s2)
  have len:((instanceTable a b t)).K (next59 j).val=b-((instanceTable a b t)).M (B j).val:=key (next59 j)
  have room:=(enough78 lo test j).2.1
  have mp:p (instanceTable a b t) z j.val≤((instanceTable a b t)).M j.val:=(Nat.sub_le _ _).trans (Nat.sub_le _ _)
  omega

theorem joint_ready (lo:5≤a) (hi:a≤8) (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (lg:D.Large) (cs:Charts78 u V x Y E)
    (st:Stable (T:=(instanceTable a b t)) (U:=blocks u V.A) (Pic E Y) g) :
    D.Simultaneous (Pic E Y) g :=
  D.adapt _ _ lg (ready u V x Y E lo hi test reg cs) st

#print axioms ready
#print axioms joint_ready
end
end RectangularH3.U2Jan.High77
