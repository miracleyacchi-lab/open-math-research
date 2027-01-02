import U2Choices78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Receiver79
open Assembly Global78 Glue78 Glue78.Relax Open78
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly T a b z U) (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets T a b c n z) (W:D.Bases) (F:Family78 T a b)

theorem same_proj {I J:Type} {k:ℕ} (P:Chart I J b k) {A B:Matrix I (Fin b) ℂ}
    (h:∀j,A (P.kill j)=B (P.kill j)) : P.projection A=P.projection B := by
  have u:P.pivot A=P.pivot B:=by ext i j; exact congrFun (h i) _
  have v:P.remCols A=P.remCols B:=by ext i j;exact congrFun (h i) _
  apply LinearMap.ext
  intro x
  unfold Chart.projection
  simp only [u,v]
  
theorem kill_place (slots:SlotsOf T a n u) (L:ChartPair T b c n z i)
    (h:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) L)
    (eq:F (killedGroup i)=(D.f (killedGroup i)).φ) :
    L.left.projection (Glue78.place u Y F)=L.left.projection (D.rebase u Y) := by
  obtain ⟨w,o,ho,rfl⟩:=h
  have ha : 0<a := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have size : T.M (i.val+2)=T.M (killedGroup i).val := by
    rw [w.mass]
    exact (periodic ha n _).symm
  let e := finCongr size
  have pos (j : Fin (T.M (i.val+2))) :
      (make w o).left.kill j=u ⟨killedGroup i,e j⟩ := by
    apply Fin.ext
    rw [(addresses w o ho).1,slots]
    unfold addr
    rw [Nat.zero_add,Nat.mod_eq_of_lt (killedGroup i).isLt]
    rfl
  apply same_proj
  intro l
  refine Eq.trans (congrArg (Glue78.place u Y F) (pos l)) (Eq.trans ?_ (congrArg (D.rebase u Y) (pos l).symm))
  rw [D.readAxis]
  have hx:Glue78.place u Y F (u ⟨killedGroup i,e l⟩)=F (killedGroup i) (Pi.single (e l) 1):=
    u.injective.extend_apply (fun v:Idx T a=>F v.1 (Pi.single v.2 1)) Y ⟨_,e l⟩
  rw [hx,eq]

#print axioms kill_place
end Receiver79
end
end RectangularH3.U2Jan.High77
