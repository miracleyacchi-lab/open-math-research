import U2MoveRows78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2300000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Global78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly T a b z U) (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets T a b c n z) (W:D.Bases) (v:Fin n → ℂ)

theorem valid_row (ha:3≤a) (run:D.Routed u Y E W)
    (j:Fin a) (x:Fin (T.M j.val)) (l:Fin (T.d j.val)) :
    (changeRow D u Y Z E W v j x l).Valid 0 := by
  have su:=(D.f j).support _ (W j l).property
  refine ⟨(D.S j).reg,(D.S j).sep _ su x,?_⟩
  intro slow τ
  change fast T z j x l=false at slow
  let Φ:=(toReceiver Y Z E (next59 j) (u ⟨j,x⟩)).comp (D.f j).φ
  change eval54 Φ ((D.S j).vary τ) (speed (D.S j).p 1) (W j l).val x=0
  by_cases low:x.val<(D.S j).p
  · exact basic54 _ _ _ _ _ su low
  have ge:=Nat.le_of_not_lt low
  have g:CentralPlan.e T z j.val=1 ∧ x.val=p T z j.val ∧
      l.val<T.d j.val-CentralPlan.r T z j.val := by
    by_contra h
    have t:fast T z j x l=true:=decide_eq_true ⟨(D.sites j).1 ▸ ge,h⟩
    exact Bool.noConfusion (slow.symm.trans t)
  have mark:(D.S j).star=true ∧ x.val=(D.S j).p:=by
    rw [(D.sites j).2,(D.sites j).1,decide_eq_true_eq]
    exact ⟨g.1,g.2.1⟩
  have ord:=run (next59 j)
  rw [(cycle59 ha j).1] at ord
  have kill:=(ord.1.starKer _ (W j l).property).mpr (ord.2.2.1 l g.2.2 g.1)
  have e:=move54 Φ (D.S j).s ((D.S j).vary τ) _ x 1 su ge one_ne_zero ((D.S j).base τ)
  rw [(D.S j).marked τ x mark,one_smul] at e
  rw [e]
  let L:=(includeAt T z (next59 j)).comp (slice ((E (next59 j)).pair.right.projection Z (Z (u ⟨j,x⟩))))
  change -L (D.special j (Pic E Y (next59 j)) (W j l).val)=0
  rw [kill,map_zero,neg_zero]

theorem all_valid (ha:3≤a) (run:D.Routed u Y E W) :
    ∀ k,(rows D u Y Z E W v k).Valid 0 := by
  rintro (q|⟨j,x,l⟩)
  · exact fixed_valid _
  exact valid_row D u Y Z E W v ha run j x l

#print axioms valid_row
#print axioms all_valid
end Global78
end
end RectangularH3.U2Jan.High77
