import U2ExtraRows78
import U2Recover78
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

theorem all_rows (ha:3≤a) (adr:Addresses u E i hp)
    (j:Repeat.Joint (site (instanceTable a b t) z i.val).q (site (instanceTable a b t) z i.val).f (site (instanceTable a b t) z i.val).b ((site (instanceTable a b t) z i.val).omitAt h) ((site (instanceTable a b t) z i.val).shared h)) :
    let R:=D.rebase u Y
    includeAt (instanceTable a b t) z i (gathered D u R Z E W v i h hp j)∈firstSpan D u R Z E W v := by
  let R:=D.rebase u Y
  rcases j with m|⟨x,l⟩|x|⟨x,l⟩
  · exact main_rows D u Y Z E W v i h hp adr m
  · exact common_rows D u R Z E W v i h hp ha adr x l
  · exact ordinary_mem D u R Z E W v i (.inr (.inl x))
  cases l using Fin.cases with
  | zero =>
    change includeAt (instanceTable a b t) z i (tensor (rightAt (D.localData u R E W v i h hp) (py R E i) (.inr (x,0)))
      (pz E i Z (.inr (.inr (.inl x)))))∈firstSpan D u R Z E W v
    rw [ordinary_at]
    exact ordinary_mem D u R Z E W v i (.inr (.inr (.inl x)))
  | succ l => exact marked_rows D u R Z E W v i h hp ha adr x l

theorem tail_rows (j:Spare (instanceTable a b t) a z i.val ⊕ Fin (flexible (instanceTable a b t) a z i.val)) :
    includeAt (instanceTable a b t) z i (bulkRows (py Y E i) (pz E i Z) j)∈ firstSpan D u Y Z E W v := by
  cases j with
  | inl x => exact ordinary_mem D u Y Z E W v i (.inr (.inr (.inr (.inl x))))
  | inr x => exact ordinary_mem D u Y Z E W v i (.inr (.inr (.inr (.inr x))))

#print axioms all_rows
#print axioms tail_rows
end Global78
end
end RectangularH3.U2Jan.High77
