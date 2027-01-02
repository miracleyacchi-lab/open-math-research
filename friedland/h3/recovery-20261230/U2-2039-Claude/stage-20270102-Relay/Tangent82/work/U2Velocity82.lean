import U2Pack82
import U2Weights82
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
open RectangularH3.DuetU2 Global78 Assembly Glue78 Glue78.Relax
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3000000
namespace Tangent82
variable {a b c t n z : ℕ} {T : Table} {i : Fin a}

variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
    (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ) (Z:Matrix (Fin n) (Fin c) ℂ)
    (E:Nets T a b c n z) (v:Fin n → ℂ) (τ:Unit → ℂ) (η:ℂ)

def stamps (j:Idx T a) := (D.S j.1).vary τ j.2
def vel (j:Idx T a) : C a :=
  v (u j) • ev j.1 + speed (m:=T.M j.1.val) (D.S j.1).p η j.2 • ev (next59 j.1)

abbrev diff {m:ℕ} (s v w:C m) (x j:Fin m) := w j * ((v j-v x)/(s j-s x))

theorem first_part (i:Fin a) (x:Fin (T.M i.val)) (w:C (T.M i.val)) :
    (fun r => ∑ p:Idx T a × Idx T a, pair1 (stamps D τ) (vel D u v η)
      (atIdx u Y) (atIdx u Z) (coeff i x w) p.1 p.2 r) =
      (∑ j, diff ((D.S i).vary τ) (readGroup u v i) w x j •
        t3 i (Y (u ⟨i,j⟩)) (Z (u ⟨i,x⟩))) +
      (∑ j, diff ((D.S i).vary τ) (speed (D.S i).p η) w x j •
        t3 (next59 i) (Y (u ⟨i,j⟩)) (Z (u ⟨i,x⟩))) := by
  funext r
  rw [Pi.add_apply,Finset.sum_apply,Finset.sum_apply,←Finset.sum_add_distrib]
  symm
  apply Fintype.sum_of_injective _ (injEdge (T:=T) i x)
  · intro p hp
    simp [pair1,coeff_off i x w p hp]
  intro j
  by_cases h:j=x
  · subst j
    simp [diff,pair1,edge]
  have ne:(⟨i,j⟩:Idx T a)≠⟨i,x⟩:=fun he=>h (injPoint (T:=T) i he)
  simp only [edge,pair1,if_neg ne,coeff_at,Pi.smul_apply,smul_eq_mul,atIdx,diff,t3,readGroup,
    stamps,vel,Pi.add_apply,div_eq_mul_inv]
  ring

theorem eval_all {m:ℕ} {B:Type} [AddCommGroup B] [Module ℂ B]
    (Φ:C m →ₗ[ℂ] B) (s v w:C m) (x:Fin m) :
    eval54 Φ s v w x=∑ j,diff s v w x j • Φ (Pi.single j 1) := by
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp only [diff,sub_self,zero_div,mul_zero,zero_smul,zero_add,eval54]

theorem project_eval (i g:Fin a) (x:Fin (T.M i.val)) (s d w:C (T.M i.val)) :
    pack T a z (eval54 ((toReceiver (D.rebase u Y) Z E g (u ⟨i,x⟩)).comp (D.f i).φ)
      s d w x) = project (D.rebase u Y) Z E (∑ j, diff s d w x j •
        t3 g (D.rebase u Y (u ⟨i,j⟩)) (Z (u ⟨i,x⟩))) := by
  rw [eval_all,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,LinearMap.comp_apply,pack_receiver,D.readAxis]

theorem project_change (W:D.Bases) (i:Fin a) (x:Fin (T.M i.val)) (l:Fin (T.d i.val)) :
    pack T a z ((changeRow D u (D.rebase u Y) Z E W v i x l).actual τ η) =
      project (D.rebase u Y) Z E (fun r => ∑ p:Idx T a × Idx T a,
        pair1 (stamps D τ) (vel D u v η) (atIdx u (D.rebase u Y)) (atIdx u Z)
          (coeff i x (W i l).val) p.1 p.2 r) := by
  rw [first_part]
  simp only [Row54.actual,Row54.partA,changeRow,zero_add,map_add,project_eval]

#print axioms project_change

end Tangent82
end
end RectangularH3.U2Jan.High77

