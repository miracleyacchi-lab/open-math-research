import U2Hall79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable {B:Site} {ι:Type} {r:ℕ} [Fintype ι] [DecidableEq ι]

def tails (Y:Points B ι r → C B.K) (j:ι ⊕ Fin r) :=
  line (Sum.elim (spare Y) (rest Y) j) B.l

def RankTest (h:B.Ok) (A:Local ℂ B) (Y:Points B ι r → C B.K) :=
  ∃ (a:Fin B.P → C B.l) (b:Fin B.q → C B.l) (c:Fin B.f → C B.l),
    Enough (span ℂ (Set.range (coreRows h A Y (Sum.elim a (Sum.elim b (Sum.elim c 0)))))) (tails Y)

theorem rank_iff (h:B.Ok) (A:Local ℂ B) (Y:Points B ι r → C B.K) :
    RankTest h A Y ↔ ∃ Z,Covers h A Y Z := by
  have ne:∀j,(tails Y j).Nonempty:=fun _=>⟨_,0,rfl⟩
  constructor
  · rintro ⟨a,b,c,g⟩
    obtain ⟨f,good,top⟩:=(hall_iff _ _ ne).mp g
    have pt (j:ι ⊕ Fin r) : ∃ z:C B.l,tensor (Sum.elim (spare Y) (rest Y) j) z=f j:=good j
    choose z eq using pt
    let Z:Points B ι r → C B.l:=Sum.elim a (Sum.elim b (Sum.elim c z))
    have be:bulkRows Y Z=f:=funext eq
    refine ⟨Z,?_⟩
    unfold Covers
    rw [be]
    exact top
  rintro ⟨Z,w⟩
  exact ⟨fun j=>Z (.inl j),fun j=>Z (.inr (.inl j)),fun j=>Z (.inr (.inr (.inl j))),
    (hall_iff _ _ ne).mpr ⟨bulkRows Y Z,fun j=>⟨tailZ Z j,rfl⟩,w⟩⟩

#print axioms rank_iff
end Receiver79
end
end RectangularH3.U2Jan.High77
