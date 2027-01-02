import U2Minor86
import U2Endpoints73
namespace RectangularH3.U2Jan.Repeat.Fill.Shared
open RectangularH3.DuetU2 Module Submodule Finset Matrix
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 34000
open CentralRounding CentralCycle CentralPlan CentralColumns
variable {a b c t n s m D i z : ℕ} {T : Table}

open Boundary CentralRate Submission

def Ordinary86 (a b t : ℕ) : Prop :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧
    ∃ E : Plan (Fin n) b c T a z,
      (∀ i : Fin a, Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) (E i)) ∧ Common E

theorem of_high (co : Core a b t) (hi : High a b t) : Ordinary86 a b t := by
  obtain ⟨lo,up,hb,ht,hu,_,_⟩ := co
  obtain ⟨_,z,small,dv,test,local86⟩ := hi
  let L := a+b-2
  let c := L+t
  let r0 := (a*b*c+(2*L+t-1))/(2*L+t)
  let m := r0/a
  let D := 2*m-b
  let s := r0*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have rt : t≤b := by omega
  have rr : r0=(a*b*c+(L+c-1))/(L+c) := by
    rw [show L+c=2*L+t by omega]
  obtain ⟨deficit,bd,ss⟩ := CentralRounding.rounded lo hb hl rr rfl (show s=_ from rfl)
  obtain ⟨pos,_,_,dt⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
  have dl : b+D=2*m := by unfold D;omega
  have env : Params a b c t r0 s m D :=
    ⟨lo,up,hb,rfl,dl,by omega,rt,dt,ss,by omega,deficit,by unfold L at *;omega⟩
  obtain ⟨E,order⟩ := prescribed_plan env (z:=z) test
  have he : expected a b (a+b-2+t)=r0 := (LowLayout.expect lo).symm
  unfold Ordinary86
  dsimp only
  rw [he]
  exact ⟨z,small,dv,test,local86,E,order,common local86 E⟩

/-- No assumed interpolation or realization result on the high central band.
    This statement covers the two tables of ordinary columns. The additional
    divided-difference parameters in A still require the incidence equations. -/
theorem ordinary86 (co : Core a b t) (edge : ¬Edge a b t) (frac : 43*b<100*t) :
    Ordinary86 a b t := by
  apply of_high co
  exact (cases_of_left co edge).resolve_left (fun low => Nat.not_le.mpr frac low.1)

theorem high_example :
    Outer 8 20000 13337 ∧ Ordinary86 8 20000 13337 := by
  obtain ⟨co,edge,nar,high⟩ := high_nonempty
  exact ⟨⟨co,edge,nar,by decide⟩,ordinary86 co edge high.1⟩

theorem central_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Middle a b t → Next.Unpaid a b t → Goal a b t) ∧
    (∀ a b t, P a b t → Outer a b t → Low a b t → Next.Unpaid a b t → Goal a b t) ∧
    (∀ a b t, P a b t → Outer a b t → 43*b<100*t → Ordinary86 a b t → Goal a b t) := by
  rw [Next.central_iff]
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨f,g,?_⟩
    rintro x y w p o frac ⟨z,bz,ez,ck,local86,_⟩
    exact h x y w p o ⟨frac,z,bz,ez,ck,local86⟩
  rintro ⟨f,g,h⟩
  exact ⟨f,g,fun x y w p o hi=>h x y w p o hi.1 (of_high o.1 hi)⟩

#print axioms ordinary86
#print axioms high_example
#print axioms central_iff
#print axioms Repeat.lemma810
#print axioms Next.covered
#print axioms Next.finite_iff
#print axioms Next.short_iff
end
end RectangularH3.U2Jan.Repeat.Fill.Shared
