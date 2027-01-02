import U2Ready78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2900000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open Assembly
variable (u:Idx T a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
   (D D':Assembly T a b z (blocks u V.A))
   (Y Y':Matrix (Fin n) (Fin b) ℂ) (E:Nets T a b c n z)
   (g:∀ i:Fin a,C (T.K i.val) ≃ₗ[ℂ] C (T.K i.val))

abbrev pivot78 (E:Nets T a b c n z) (Y:Matrix (Fin n) (Fin b) ℂ) (i:Fin a) :=
  ((E i).pair.left.pivot Y).det

def Rescaled :=
  ∀ i:Fin a,pivot78 E Y i ≠ 0 ∧ pivot78 E Y' i ≠ 0 ∧
    ∀ w,pivot78 E Y i • Pic E Y' i w=pivot78 E Y' i • Pic E Y i w

theorem same_chart (reg:Regular V.A) (slots:SlotsOf T a n u)
    (eq:blocks u Y=blocks u V.A) (eq':blocks u Y'=blocks u V.A) (cs:Charts78 u V x Y E) :
    Charts78 u V x Y' E ∧ Rescaled Y Y' E := by
  have k (i:Fin a) : ((E i).pair.left.dropped Y=(E i).pair.left.dropped V.A) ∧
      ((E i).pair.left.dropped Y'=(E i).pair.left.dropped V.A) := by
    obtain ⟨_,lay,_⟩:=cs i
    unfold Chart.dropped
    rw [kill_block u slots (E i).pair lay.1,kill_block u slots (E i).pair lay.1,
      kill_block u slots (E i).pair lay.1,eq,eq']
    exact ⟨rfl,rfl⟩
  have ok (i:Fin a) : pivot78 E Y i≠0 :=
    (Chart.reproject (pivot_regular (E i).pair.left reg) (k i).1).1
  constructor
  · intro i
    obtain ⟨h,lay,pj,_⟩:=cs i
    have q:=(Chart.reproject (ok i) ((k i).2.trans (k i).1.symm)).2.1
    exact ⟨h,lay,pj,q,(kill_preserved u slots (E i).pair lay.1 _ V.A eq'.symm q).trans
      (kill_block u slots (E i).pair lay.1 _)⟩
  intro i
  obtain ⟨q,_,r⟩:=Chart.reproject (ok i) ((k i).2.trans (k i).1.symm)
  exact ⟨ok i,q,r⟩

theorem rescaled_act (e:Rescaled Y Y' E) (j:Fin a)
    (h:∀ w,Pic E Y (next59 j) ((D'.f j).φ w)=g (next59 j) (Pic E Y (next59 j) ((D.f j).φ w))) :
    ∀ w,pivot78 E Y (next59 j) • Pic E Y' (next59 j) ((D'.f j).φ w)=
      pivot78 E Y' (next59 j) • g (next59 j) (Pic E Y (next59 j) ((D.f j).φ w)) := by
  intro w
  exact ((e (next59 j)).2.2 _).trans (congrArg (fun v:C (T.K (next59 j).val)=>pivot78 E Y' (next59 j) • v) (h w))

#print axioms same_chart
#print axioms rescaled_act
end
end RectangularH3.U2Jan.High77
