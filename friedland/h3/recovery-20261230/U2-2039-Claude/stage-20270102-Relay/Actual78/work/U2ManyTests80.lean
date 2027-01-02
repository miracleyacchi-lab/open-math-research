import U2QuotTests80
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
namespace Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable {r:ℕ}
def tile (e:Fin r ↪ Fin k) (l:ℕ) (j:Fin r × Fin l) := tensor (eu (e j.1)) (eu j.2)
theorem tile_li (e:Fin r ↪ Fin k) (l:ℕ) :
    LinearIndependent ℂ (tile e l) := by
  let read:Repeat.V k l →ₗ[ℂ] ((Fin r × Fin l) → ℂ):=
    {toFun:=fun v j=>v (e j.1) j.2,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  apply LinearIndependent.of_comp read
  have eq:read ∘ tile e l=⇑(Pi.basisFun ℂ (Fin r × Fin l)):=by
    funext j t
    rcases j with ⟨a,b⟩
    rcases t with ⟨c,d⟩
    by_cases h:c=a <;> by_cases g:d=b <;>
      simp [read,tile,tensor,eu,Pi.basisFun_apply,h,g,e.injective.eq_iff]
  rw [eq]
  exact (Pi.basisFun ℂ _).linearIndependent

variable {ι:Type} [Fintype ι] [DecidableEq ι] {q:ℕ} {B:Site}

theorem many (h:B.Ok) (A:Local ℂ B) (Y:Points B ι q → C B.K) (Z:Points B ι q → C B.l)
    (I:Finset (ι ⊕ Fin q)) (e:Fin r ↪ Fin B.K)
    (cap:B.K*B.l ≤ r*B.l+Iᶜ.card)
    (seen:∀j:Fin r,∃d∈I, Sum.elim (spare Y) (rest Y) d=eu (e j)) :
    testOne h A Y Z I := by
  let P:=Sum.elim (spare Y) (rest Y)
  have sub:span ℂ (Set.range (tile e B.l)) ≤ I.sup (row P B.l):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    obtain ⟨d,hd,eq⟩:=seen i
    apply Finset.le_sup (f:=row P B.l) hd
    exact Submodule.subset_span ⟨eu j,by change tensor (P d) (eu j)=tensor (eu (e i)) (eu j);rw [show P d=_ from eq]⟩
  have le:=Submodule.finrank_mono (sub.trans (le_sup_right (a:=
    (Repeat.Fill.Shared.adapt (replaceY A Y) Z).core h)))
  rw [finrank_span_eq_card (tile_li _ _),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at le
  have vol:finrank ℂ (Repeat.V B.K B.l)=B.K*B.l:=by simp [Repeat.V,Module.finrank_pi_fintype]
  unfold testOne extended
  rw [vol]
  exact cap.trans (Nat.add_le_add_right le _)

#print axioms tile_li
#print axioms many
end Pieces80
end
end RectangularH3.U2Jan.High77
