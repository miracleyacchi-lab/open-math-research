import U2Labels82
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

def edge (i:Fin a) (x j:Fin (T.M i.val)) : Idx T a × Idx T a := (⟨i,x⟩,⟨i,j⟩)
def point (T:Table) (i:Fin a) (j:Fin (T.M i.val)) : Idx T a := ⟨i,j⟩

theorem injEdge (i:Fin a) (x:Fin (T.M i.val)) : Function.Injective (edge (T:=T) i x) := by
  intro j k e
  apply eq_of_heq
  simpa only [edge,Prod.mk.injEq,Sigma.mk.injEq,true_and] using e

theorem injPoint (i:Fin a) : Function.Injective (point T i) := by
  intro j k e
  apply eq_of_heq
  simpa only [point,Sigma.mk.injEq,true_and] using e

def coeff (i:Fin a) (x:Fin (T.M i.val)) (w:C (T.M i.val)) (p q:Idx T a) : ℂ :=
  Function.extend (edge (T:=T) i x) w 0 (p,q)

theorem coeff_at (i:Fin a) (x:Fin (T.M i.val)) (w:C (T.M i.val)) (j:Fin (T.M i.val)) :
    coeff (T:=T) i x w ⟨i,x⟩ ⟨i,j⟩=w j :=
  (injEdge (T:=T) i x).extend_apply w 0 j

theorem coeff_off (i:Fin a) (x:Fin (T.M i.val)) (w:C (T.M i.val)) (p:Idx T a × Idx T a)
    (h:p∉ Set.range (edge (T:=T) i x)) : coeff i x w p.1 p.2=0 :=
  Function.extend_apply' (f:=edge (T:=T) i x) w (0:Idx T a × Idx T a → ℂ) p h

theorem coeff_ok (i:Fin a) (x:Fin (T.M i.val)) (w:C (T.M i.val))
    (s:Idx T a → ℂ) (dist:Function.Injective (fun j=>s ⟨i,j⟩)) :
    WmOK group s (coeff i x w) := by
  intro p q ne nz
  have mem:(p,q)∈Set.range (edge (T:=T) i x) :=
    by_contra fun h=>nz (coeff_off i x w (p,q) h)
  obtain ⟨j,e⟩:=mem
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj e
  exact ⟨rfl,fun h=>ne (by rw [dist h])⟩

variable (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ) (Z:Matrix (Fin n) (Fin c) ℂ)

theorem zero_part (i:Fin a) (x:Fin (T.M i.val)) (w:C (T.M i.val))
    (r:Fin a × Fin b × Fin c) :
    (∑ p:Idx T a × Idx T a, pair0 group next59 (atIdx u Y) (atIdx u Z)
        (coeff i x w) p.1 p.2 r) =
      ev (next59 (back i)) r.1 * (weighted u Y i w r.2.1 * Z (u ⟨i,x⟩) r.2.2) := by
  symm
  unfold weighted
  rw [Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]
  apply Fintype.sum_of_injective _ (injEdge (T:=T) i x)
  · intro p hp
    rw [pair0,coeff_off i x w p hp,zero_mul]
  · intro j
    simp only [pair0,edge,coeff_at,group,atIdx,Pi.smul_apply,smul_eq_mul]
    ring

theorem relation (ha:3≤a) (i:Fin a) (x:Fin (T.M i.val)) (w:C (T.M i.val))
    (mem:weighted u Y i w ∈ blocks u Y (next59 i)) :
    ∃ γ:Idx T a → C c, RelOK group next59 (atIdx u Y) (atIdx u Z) 0 γ 0 (coeff i x w) := by
  obtain ⟨d,hd⟩:=(mem_span_range_iff_exists_fun ℂ).mp mem
  let f : Fin (T.M (next59 i).val) → C c := fun j => (-d j) • Z (u ⟨i,x⟩)
  let γ : Idx T a → C c := Function.extend (point T (next59 i)) f 0
  refine ⟨γ,fun r=>?_⟩
  have eq : (∑ j,ev (group j) r.1 * (atIdx u Y j r.2.1 * γ j r.2.2)) =
      -(ev (next59 (back i)) r.1 * (weighted u Y i w r.2.1 * Z (u ⟨i,x⟩) r.2.2)) := by
    symm
    rw [←hd,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum,←Finset.sum_neg_distrib]
    apply Fintype.sum_of_injective _ (injPoint (T:=T) (next59 i))
    · intro j hj
      have e:γ j=0:=Function.extend_apply' (f:=point T (next59 i)) f (0:Idx T a → C c) j hj
      simp [e]
    · intro j
      rw [show γ (point T (next59 i) j)=f j from (injPoint (T:=T) _).extend_apply _ _ _]
      simp only [point,f,atIdx,group,step_back ha,Pi.smul_apply,smul_eq_mul]
      ring
  rw [eq,zero_part]
  simp

#print axioms relation

end Tangent82
end
end RectangularH3.U2Jan.High77
