import U2Quota81
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly T a b z U) (u:Idx T a ↪ Fin n)
    (Y:Matrix (Fin n) (Fin b) ℂ)
    (Q:C b →ₗ[ℂ] C k) (L:Trial T a k)

/-- Change a single label within a selected list. Unselected coordinates
in this block are allowed to move. All other blocks are preserved. -/
theorem block_step (fl:D.Flexible) (ok:Inside D Q L) (g:Fin a) (full:(U g).map Q=⊤)
    (J:Finset (Fin (T.M g.val))) (small:(basicPart (p T z g.val) J).card≤allowance T z g.val)
    (d:Fin (T.M g.val)) (hd:d∈J) (y:C k) :
    ∃ H:Trial T a k,Inside D Q H ∧ (∀ j:Fin a,j≠g → H j=L j) ∧
      imageAt u Y Q H (u ⟨g,d⟩)=y ∧
      ∀ r:Fin n,r≠u ⟨g,d⟩ → (∀ s,r=u ⟨g,s⟩ → s∈J) →
        imageAt u Y Q H r=imageAt u Y Q L r := by
  let f:=fun s:↥J=>if s.val=d then y else L g (Pi.single s.val 1)
  obtain ⟨F,legal,_,eq⟩:=select_cols full (ok g) J (free_axes D fl g J small) f
  let H:Trial T a k:=Function.update L g F
  have atg:H g=F:=Function.update_self _ _ _
  have ne (j:Fin a) (e:j≠g):H j=L j:=Function.update_of_ne e _ _
  refine ⟨H,?_,ne,?_,?_⟩
  · intro j
    by_cases e:j=g
    · subst j;rw [atg];exact legal
    rw [ne j e]
    exact ok j
  · rw [shift_eq]
    change H g (Pi.single d 1)=y
    rw [atg]
    exact (eq ⟨d,hd⟩).trans (if_pos rfl)
  intro r ehr he
  by_cases hit:∃ x,u x=r
  · obtain ⟨⟨j,s⟩,rfl⟩:=hit
    rw [shift_eq,shift_eq]
    change H j (Pi.single s 1)=L j (Pi.single s 1)
    by_cases e:j=g
    · subst j
      have ns:s≠d:=by intro t;subst s;exact ehr rfl
      rw [atg]
      exact (eq ⟨s,he s rfl⟩).trans (if_neg ns)
    rw [ne j e]
  simp [imageAt,Function.extend,hit]

#print axioms block_step

end Flex81
end
end RectangularH3.U2Jan.High77

