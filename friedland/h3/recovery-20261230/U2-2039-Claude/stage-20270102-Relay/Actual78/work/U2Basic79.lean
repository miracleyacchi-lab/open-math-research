import U2Max79
import U2Onto79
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

variable {d p h:ℕ} {s:C m} {x y:ℂ}

def basicPart (p:ℕ) (I:Finset (Fin m)) := I.filter fun l=>l.val<p

theorem off_basic (I:Finset (Fin m)) (L:Submodule ℂ (C m))
    (supp:∀w∈L,Supp p w) (dj:Disjoint (baseCols (basicPart p I)) L) :
    Disjoint (baseCols I) L := by
  let cut:C m →ₗ[ℂ] C m :=
    { toFun:=fun w j=>if j.val<p then w j else 0
      map_add':=by intro u v;funext j;simp only [Pi.add_apply];split <;> simp
      map_smul':=by intro u v;funext j;simp only [Pi.smul_apply,RingHom.id_apply];split <;> simp }
  have small:baseCols I ≤ (baseCols (basicPart p I)).comap cut := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change cut (Pi.single i.val 1)∈baseCols (basicPart p I)
    by_cases h:i.val.val<p
    · have e:cut (Pi.single i.val 1)=Pi.single i.val 1:=by
        funext j
        by_cases he:j=i.val
        · subst j;simp [cut,h]
        simp [cut,Pi.single_eq_of_ne he]
      rw [e]
      exact Submodule.subset_span ⟨⟨i.val,Finset.mem_filter.mpr ⟨i.2,h⟩⟩,rfl⟩
    have e:cut (Pi.single i.val 1)=0:=by
      funext j
      by_cases he:j=i.val
      · subst j;simp [cut,h]
      simp [cut,Pi.single_eq_of_ne he]
    rw [e]
    exact Submodule.zero_mem _
  apply Submodule.disjoint_def.mpr
  intro w hw hl
  have h:cut w∈baseCols (basicPart p I):=small hw
  have eq:cut w=w:=by
    funext j
    by_cases t:j.val<p
    · simp [cut,t]
    simp [cut,t,supp _ hl j (le_of_not_gt t)]
  exact Submodule.disjoint_def.mp dj _ (eq ▸ h) hl

variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)

def allowance (T:Table) (z j:ℕ) := CentralPlan.p T z j-2*T.d j

theorem free_axes (fl:D.Flexible) (j:Fin a) (I:Finset (Fin (T.M j.val)))
    (room:(basicPart (CentralPlan.p T z j.val) I).card≤allowance T z j.val) :
    Disjoint (baseCols I) ((D.f j).W ⊔ latent D j) := by
  apply off_basic (p:=CentralPlan.p T z j.val)
  · intro w hw k hk
    obtain ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hw
    rw [←(D.sites j).1] at hk
    have eq:=(D.f j).support u ((D.sizes j).1 hu) k hk
    simp [diagonal,(D.f j).support _ hr k hk,eq]
  by_cases r:2*T.d j.val≤CentralPlan.p T z j.val
  · exact fl j _ (by unfold allowance at room;omega)
  have e:basicPart (CentralPlan.p T z j.val) I=∅:=Finset.card_eq_zero.mp (by unfold allowance at room;omega)
  rw [e]
  have e0:baseCols (∅:Finset (Fin (T.M j.val))) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_⟩
    exact (Finset.notMem_empty _ i.2).elim
  exact disjoint_bot_left.mono_left e0

#print axioms off_basic
#print axioms free_axes
end Receiver79
end
end RectangularH3.U2Jan.High77
