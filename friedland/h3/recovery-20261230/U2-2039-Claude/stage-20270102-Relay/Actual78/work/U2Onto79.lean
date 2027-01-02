import U2Summary79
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
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable (u:Idx T a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
  (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets T a b c n z)

/-- Every sender except the killed block maps onto the whole second quotient. -/
theorem all_onto (test:ChecksRep T a z) (reg:Regular V.A) (cs:Charts78 u V x Y E)
    (i j:Fin a) (ne:j≠killedGroup i) :
    (blocks u V.A j).map (Pic E Y i)=⊤ := by
  obtain ⟨_,lay,_,q,ker⟩:=cs i
  rw [←LinearMap.range_domRestrict]
  apply LinearMap.range_eq_top.mpr
  apply onto_block _ q.1
  rw [ker]
  obtain ⟨w,_,_,_⟩:=lay.1
  apply sum_rows _ _ reg _ _ ne
  have ha:=w.ha
  have step:(T).M (i.val+2)=(T).M (killedGroup i).val := by
    rw [w.mass]
    exact (periodic (by omega:0<a) n _).symm
  have v:=w.left
  change (T).M (i.val+2)+(T).K i.val=b at v
  have pk:=(test _ j.isLt).2.2.2.2.1 _ i.isLt
  have m:p T z j.val≤(T).M j.val:=(Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have le:T.K i.val ≤ T.M j.val := (Nat.le_add_right _ _).trans (pk.trans m)
  rw [←step, Nat.add_comm,←v]
  exact Nat.add_le_add_left le _

variable {M N R:Submodule ℂ (C b)} {A B:Submodule ℂ (C m)}
  {Q:C b →ₗ[ℂ] C k} {L:C m →ₗ[ℂ] C k}

theorem previous (full:M.map Q=⊤) (ker:Q.ker=R) :
    Feasible A B M N R Q L ↔
      (∀w∈A,L w∈(M ⊓ N).map Q) ∧ ∀ w∈B,L w=0 := by
  constructor
  · intro p
    refine ⟨p.2.1,fun w hw=>?_⟩
    obtain ⟨u,hu,r⟩:=p.2.2.1 w hw
    exact r.symm.trans (LinearMap.mem_ker.mp (ker.symm ▸ hu.2))
  rintro ⟨fa,fb⟩
  refine ⟨by rw [full];exact fun _=>Submodule.mem_top,fa,?_,?_⟩
  · intro w hw
    rw [fb w hw]
    exact Submodule.zero_mem _
  intro w hw
  rw [fb w hw.2]
  exact Submodule.zero_mem _

#print axioms all_onto
#print axioms previous
end Receiver79
end
end RectangularH3.U2Jan.High77
