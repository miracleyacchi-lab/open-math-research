import U2Paired78
import U2Basic78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2200000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {U:Fin a → Submodule ℂ (C b)}
abbrev Nets (T:Table) (a b c n z:ℕ) := (i:Fin a) → Net T a b c n z i.val
abbrev Pic (E:Nets T a b c n z) (Y:Matrix (Fin n) (Fin b) ℂ) (i:Fin a) :=
  (E i).pair.left.projection Y
namespace Assembly
variable (D:Assembly T a b z U) (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets T a b c n z)
abbrev Bases := (i:Fin a) → D.Family i

def Routed (W:D.Bases) :=
  ∀ i:Fin a, D.Images u Y (prev59 i) (Pic E Y i) ∧
    D.Ordered (prev59 i) (Pic E Y i) (W (prev59 i))

theorem arrange (ha:3≤a) (test:ChecksRep T a z)
    (kern:∀ i,LinearMap.ker (Pic E (D.rebase u Y) i)=U (killedGroup i)) :
    ∃ W:D.Bases,D.Routed u (D.rebase u Y) E W := by
  have h (j:Fin a) : CentralPlan.r T z j.val < T.d j.val :=
    Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0<2) (test _ j.isLt).1)
  have im (j:Fin a) : D.Images u (D.rebase u Y) j (Pic E (D.rebase u Y) (next59 j)) := by
    apply D.images _ _ _ _ _ (h j)
    rw [kern,←prev_target ha,(cycle59 ha j).1]
  choose W o using fun j=>D.order _ _ (im j) (h j)
  refine ⟨W,fun i=>?_⟩
  have m:=im (prev59 i)
  have v:=o (prev59 i)
  rw [(cycle59 ha i).2.1] at m v
  exact ⟨m,v⟩
end Assembly

def Charts78 (u:Idx T a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
    (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets T a b c n z) :=
  ∀ i:Fin a, ∃ h:(site T z i.val).Ok, Layout T a b c n z i.val (E i) ∧
    (E i).pair.Projected h ((E i).wired V ((own T a z i.val).ev x)) V.A V.Z ∧
    (E i).pair.left.IsQuotient Y ∧ LinearMap.ker (Pic E Y i)=blocks u V.A (killedGroup i)

theorem charts_of_transfer {u:Idx T a ↪ Fin n} {V:Data n b c ℂ} {x:Coord → ℂ}
    {D:Assembly T a b z (blocks u V.A)} (slots:SlotsOf T a n u)
    (tr:Transfer u D V (D.rebase u V.A) x) :
    ∃ E:Nets T a b c n z, Charts78 u V x (D.rebase u V.A) E := by
  have one (i:Fin a):∃ (E:Net T a b c n z i.val) (h:(site T z i.val).Ok),
      Layout T a b c n z i.val E ∧
      E.pair.Projected h (E.wired V ((own T a z i.val).ev x)) V.A V.Z ∧
      E.pair.left.IsQuotient (D.rebase u V.A) ∧
      LinearMap.ker (E.pair.left.projection (D.rebase u V.A))=blocks u V.A (killedGroup i) := by
    obtain ⟨h,E,_,lay,_,proj,_,_,q,_⟩:=tr i
    exact ⟨E,h,lay,proj,q,(kill_preserved u slots E.pair lay.1 _ V.A
      (D.blocks_eq _ _).symm q).trans (kill_block u slots E.pair lay.1 _)⟩
  choose E h using one
  exact ⟨E,h⟩
#print axioms Assembly.arrange
#print axioms charts_of_transfer
end
end RectangularH3.U2Jan.High77
