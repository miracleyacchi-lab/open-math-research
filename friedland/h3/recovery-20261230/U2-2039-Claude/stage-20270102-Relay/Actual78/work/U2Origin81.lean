import U2Dense81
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


variable (u:Idx T a ↪ Fin n) (E:Nets T a b c n z) (i:Fin a)

def Previous (I:Index T a z i.val) :=
  ∀d∈I,∃ r,labelAt E i d=u ⟨prev59 i,r⟩

theorem origin (slots:SlotsOf T a n u)
    (pr:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (d:Spare T a z i.val) :
    ∃ g:Fin a,g≠i ∧ g≠killedGroup i ∧ ∃r,labelAt E i (.inl d)=u ⟨g,r⟩ := by
  obtain ⟨w,o,ho,eq⟩:=pr
  have ha:=w.ha
  let g:Fin a:=⟨source a i.val d.1.val,Nat.mod_lt _ (by omega)⟩
  have high:3+d.1.val<a:=by omega
  have chk (t:ℕ) (ht:t≤2) : (i.val+(3+d.1.val))%a≠(i.val+t)%a:=by
    intro e
    have red (x:ℕ) (lt:x<2*a):x%a=if x<a then x else x-a:=by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [red _ (by omega),red (i.val+t) (by omega)] at e
    split_ifs at e <;> omega
  have ge:g.val=(i.val+(3+d.1.val))%a:=by simp [g,source,Nat.add_assoc]
  refine ⟨g,?_,?_,?_⟩
  · intro e
    apply chk 0 (by decide)
    rw [←ge,e,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
  · intro e
    apply chk 2 (by decide)
    rw [←ge,e]
    rfl
  have lt:d.2.val<p T z g.val:=d.2.isLt
  have l:d.2.val<T.M g.val:=by rw [w.split _ g.isLt];omega
  refine ⟨⟨d.2.val,l⟩,?_⟩
  apply Fin.ext
  unfold labelAt
  rw [eq,(addresses w o ho).2.2.2.2.2.2,slots]
  simp only [addr,Nat.zero_add,Nat.mod_mod,ge]

theorem ordinary (slots:SlotsOf T a n u)
    (pr:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (I:Index T a z i.val) (only:OnlyBasic (i:=i) I) (bad:¬Previous u E i I) :
    ∃ g:Fin a,g≠i ∧ g≠prev59 i ∧ g≠killedGroup i ∧ (collect u E i I g).Nonempty := by
  unfold Previous at bad
  push Not at bad
  obtain ⟨d,hd,no⟩:=bad
  rcases d with d|d
  · obtain ⟨g,gi,gk,r,eq⟩:=origin u E i slots pr d
    refine ⟨g,gi,?_,gk,r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨_,hd,eq⟩⟩⟩
    rintro rfl
    exact no r eq
  exact (only _ hd).elim

#print axioms origin
#print axioms ordinary

end Flex81
end
end RectangularH3.U2Jan.High77

