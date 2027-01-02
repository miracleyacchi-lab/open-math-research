import U2Final81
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

def back (i:Fin a) := prev59 (prev59 i)
def group (j:Idx T a) := back j.1

theorem two (ha:3≤a) (i:Fin a) : killedGroup i = next59 (next59 i) := by
  apply Fin.ext
  change (i.val+2)%a=_
  by_cases h : i.val+2<a
  · rw [Nat.mod_eq_of_lt h]
    simp only [next59,if_pos (show i.val+1<a by omega),if_pos h]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [next59]
  split_ifs <;> omega

theorem back_iff (ha:3≤a) (i j:Fin a) : back j=i ↔ j=killedGroup i := by
  rw [two ha]
  constructor
  · rintro rfl
    rw [back,(cycle59 ha _).2.1,(cycle59 ha _).2.1]
  · rintro rfl
    rw [back,(cycle59 ha _).1,(cycle59 ha _).1]

theorem back_inj (ha:3≤a) : Function.Injective (@back a) := by
  intro x y h
  rw [(back_iff ha _ _).mp h,←(back_iff ha _ y).mp rfl]

theorem step_back (ha:3≤a) (i:Fin a) : next59 (back i) = back (next59 i) := by
  rw [back,back,(cycle59 ha _).1,(cycle59 ha _).2.1]

theorem step_iff (ha:3≤a) (i j:Fin a) : next59 (back j)=i ↔ j=next59 i := by
  rw [step_back ha,back_iff ha,two ha]
  exact (Function.LeftInverse.injective (show Function.LeftInverse (@prev59 a) next59 from
    fun x=>(cycle59 ha x).1)).eq_iff

def atIdx (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ) (j:Idx T a) := Y (u j)

theorem image_block (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (f:Fin a → Prop) (h:∀j,f j ↔ j=i) :
    span ℂ (atIdx u Y '' {j | f j.1}) = blocks u Y i := by
  unfold blocks
  congr 1
  ext y
  constructor
  · rintro ⟨⟨j,k⟩,hj,rfl⟩
    obtain rfl := (h j).mp hj
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨i,k⟩,(h i).mpr rfl,rfl⟩

theorem card_idx (ha:0<a) (mass:T.M=M a n) : Fintype.card (Idx T a) = n := by
  simp only [Idx,Fintype.card_sigma,Fintype.card_fin,mass]
  exact counts59 ha n

#print axioms card_idx
#print axioms step_iff

end Tangent82
end
end RectangularH3.U2Jan.High77

