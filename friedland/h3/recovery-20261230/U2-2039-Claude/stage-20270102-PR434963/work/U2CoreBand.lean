import U2Raw
import U2Sixty
import U2RootBand
namespace RectangularH3.U2Jan.Boundary
open CentralRate CentralRounding
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
variable {a b t r m D : ℕ}

theorem core_lower (c : Core a b t) : 14*b≤t*t := by
  obtain ⟨ha,hu,hb,ht,lim,act,non⟩ := c
  by_cases h : 19226≤b
  · have := act h
    have k := Nat.mul_le_mul_right t (show 70≤t by omega)
    omega
  have l : 520≤t := by
    have hl : a+b-2+2=a+b := by omega
    have d : 2*(2*mass a b t-b)≤t := (removeFloors ha hb hl hu ht (by omega) rfl rfl).2.2.2
    omega
  have := Nat.mul_le_mul l l
  omega

theorem core_grid (h : Core a b t) (e : 5*t+140≤b) : Goal a b t :=
  Room.root_band h.1 h.2.1 h.2.2.1 (core_lower h) e

def BlockRange (a b t : ℕ) := Core a b t ∧ b<5*t+140 ∧ 3*t+150≤b

theorem shape_data (h : BlockRange a b t) (hr : r=expected a b (a+b-2+t))
    (hm : m=r/a) (hd : D=2*m-b) :
    b+D=2*m ∧ 7*D+120≤b ∧ 2*D+6≤t ∧
    ∀ i : Fin a,m≤count59 r i ∧ count59 r i≤m+1 := by
  obtain ⟨⟨lo,up,hb,ht,lim,_⟩,left,right⟩ := h
  rw [←Room.rank_eq lo] at hr
  have hl : a+b-2+2=a+b := by omega
  obtain ⟨e,_,w,v⟩ := Compact.widerRates lo up hb (by omega) right hl hr hm hd
  refine ⟨e,w,v,fun i => ?_⟩
  rw [hm]
  exact CentralRounding.range (by omega : 0<a) _ _

variable (h : BlockRange a b t)
local notation "R0" => expected a b (a+b-2+t)
local notation "D0" => 2*(R0/a)-b
local notation "Q0" => ((R0/a-1)/2)

def layout : Compact.Plan a where
  lo := h.1.1
  hi := h.1.2.1
  D := D0+2
  h := shared59 b R0
  v := shared59 b R0
  n i j := if j=0 then Q0 else if j=1 then count59 R0 i-Q0-1 else 1
  one _ := rfl
  plenty := by
    intro i j ne
    obtain ⟨e,w,_,size⟩ := shape_data h rfl rfl rfl
    have q := size i
    split_ifs <;> omega
  first _ := le_rfl
  last i := by
    obtain ⟨e,_,_,size⟩ := shape_data h rfl rfl rfl
    have u := size i
    have v := size (next59 i)
    unfold shared59
    omega
  allB _ := rfl

theorem layout_size (i : Fin a) : (layout h).M i=count59 R0 i := by
  obtain ⟨e,w,_,size⟩ := shape_data h rfl rfl rfl
  have q := size i
  change Q0+(count59 R0 i-Q0-1)+1=count59 R0 i
  omega

theorem assemble (raw : ∀ i,(layout h).Raw i b (a+b-2+t)) : Goal a b t := by
  obtain ⟨e,w,v,size⟩ := shape_data h rfl rfl rfl
  have lo := h.1.1
  apply (layout h).from_raw _ _ _ raw
  · rw [Compact.Plan.total]
    exact (Finset.sum_congr rfl (fun i _ => layout_size h i)).trans (counts59 (by omega) _)
  · intro i
    rw [layout_size,layout_size]
    have q := size i
    have z := size (next59 i)
    change b+(count59 R0 i+count59 R0 (next59 i)-b)=_
    omega
  intro i
  rw [layout_size,layout_size]
  have q := size i
  have z := size (prev59 i)
  omega

theorem low_reduction (active : Core a b t) (near : 3*t+150≤b)
    (hard : ∀ h : BlockRange a b t, ¬(a ∣ R0 ∨ Compact.Ample a b (a+b-2+t)) →
      Narrow.Left a b (a+b-2+t) → ∀ i,(layout h).Raw i b (a+b-2+t)) : Goal a b t := by
  by_cases easy : 5*t+140≤b
  · exact core_grid active easy
  have hb := active.2.2.1
  by_cases ok : a ∣ R0 ∨ Compact.Ample a b (a+b-2+t)
  · exact Compact.wideStrip active.1 active.2.1 hb (by omega) near rfl ok
  exact Narrow.reduce (fun left => assemble ⟨active,by omega,near⟩ (hard _ ok left))

#print axioms core_grid
#print axioms assemble
#print axioms low_reduction
end
end RectangularH3.U2Jan.Boundary
