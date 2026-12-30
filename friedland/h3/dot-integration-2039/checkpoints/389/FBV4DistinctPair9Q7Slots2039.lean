import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/- SOURCE ONLY. The only new q7 local algebra in DISTINCT pair9, b0.
The five actual groups per color have residual slots (3,4),(0,1),
(0,2),(1,2),(5). True marked PB weights λ=1,2,3 and the actual receiver
owner1 PA marked moments (PM, coefficient 1 after other B vanish) kill
each two-group marked slot. Tail positions are unique. No rank computation,
nor any assertion of the common actual V4 witness. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

abbrev DP9Color2039 := Fin 3
abbrev DP9LocalGroup2039 := Fin 5
abbrev DP9Slot2039 := Fin 6
abbrev DP9QCoord2039 := Fin 7

def dp9Q7Used2039 (g:DP9LocalGroup2039) (s:DP9Slot2039):Bool:=
  if g.val=0 then decide (s.val=3 ∨ s.val=4)
  else if g.val=1 then decide (s.val=0 ∨ s.val=1)
  else if g.val=2 then decide (s.val=0 ∨ s.val=2)
  else if g.val=3 then decide (s.val=1 ∨ s.val=2)
  else decide (s.val=5)

def dp9Q7Weight2039 (g:DP9LocalGroup2039):ℂ :=
  if g.val=2 then 2 else if g.val=3 then 3 else 1

def dp9MarkSlot2039 (s:Fin 3):DP9Slot2039:=⟨s.val,by omega⟩
def dp9TailSlot2039 (s:Fin 3):DP9Slot2039:=⟨s.val+3,by omega⟩

/-- True two weighted/unweighted moment rows isolate each literal marked
pair of remaining owner slots. Actual tail rows are single-color unique. -/
theorem dp9Q7SlotsZero2039 (u:DP9Color2039→DP9LocalGroup2039→DP9Slot2039→ℂ)
    (unused:∀ c g s,dp9Q7Used2039 g s=false→u c g s=0)
    (PB:∀ c (s:Fin 3),∑ g:DP9LocalGroup2039,dp9Q7Weight2039 g*u c g (dp9MarkSlot2039 s)=0)
    (PM:∀ c (s:Fin 3),∑ g:DP9LocalGroup2039,u c g (dp9MarkSlot2039 s)=0)
    (PT:∀ c (s:Fin 3),∑ g:DP9LocalGroup2039,u c g (dp9TailSlot2039 s)=0):
    ∀ c g s,u c g s=0:=by
  intro c
  have h10:u c 1 0=0:=by
    have z0:=unused c 0 0 (by decide +kernel)
    have z3:=unused c 3 0 (by decide +kernel)
    have z4:=unused c 4 0 (by decide +kernel)
    have p:=PB c 0
    have m:=PM c 0
    norm_num [dp9Q7Weight2039,dp9MarkSlot2039,Fin.sum_univ_succ,z0,z3,z4] at p m
    linear_combination 2*m-p
  have h20:u c 2 0=0:=by
    have z0:=unused c 0 0 (by decide +kernel)
    have z3:=unused c 3 0 (by decide +kernel)
    have z4:=unused c 4 0 (by decide +kernel)
    have m:=PM c 0
    norm_num [dp9MarkSlot2039,Fin.sum_univ_succ,z0,h10,z3,z4] at m
    exact m
  have h11:u c 1 1=0:=by
    have z0:=unused c 0 1 (by decide +kernel)
    have z2:=unused c 2 1 (by decide +kernel)
    have z4:=unused c 4 1 (by decide +kernel)
    have p:=PB c 1
    have m:=PM c 1
    norm_num [dp9Q7Weight2039,dp9MarkSlot2039,Fin.sum_univ_succ,z0,z2,z4] at p m
    have hm:(2:ℂ)*u c 1 1=0:=by linear_combination 3*m-p
    exact (mul_eq_zero.mp hm).resolve_left (by norm_num)
  have h31:u c 3 1=0:=by
    have z0:=unused c 0 1 (by decide +kernel)
    have z2:=unused c 2 1 (by decide +kernel)
    have z4:=unused c 4 1 (by decide +kernel)
    have m:=PM c 1
    norm_num [dp9MarkSlot2039,Fin.sum_univ_succ,z0,h11,z2,z4] at m
    exact m
  have h22:u c 2 2=0:=by
    have z0:=unused c 0 2 (by decide +kernel)
    have z1:=unused c 1 2 (by decide +kernel)
    have z4:=unused c 4 2 (by decide +kernel)
    have p:=PB c 2
    have m:=PM c 2
    norm_num [dp9Q7Weight2039,dp9MarkSlot2039,Fin.sum_univ_succ,z0,z1,z4] at p m
    linear_combination 3*m-p
  have h32:u c 3 2=0:=by
    have z0:=unused c 0 2 (by decide +kernel)
    have z1:=unused c 1 2 (by decide +kernel)
    have z4:=unused c 4 2 (by decide +kernel)
    have m:=PM c 2
    norm_num [dp9MarkSlot2039,Fin.sum_univ_succ,z0,z1,h22,z4] at m
    exact m
  have h03:u c 0 3=0:=by
    have z1:=unused c 1 3 (by decide +kernel)
    have z2:=unused c 2 3 (by decide +kernel)
    have z3:=unused c 3 3 (by decide +kernel)
    have z4:=unused c 4 3 (by decide +kernel)
    have m:=PT c 0
    norm_num [dp9TailSlot2039,Fin.sum_univ_succ,z1,z2,z3,z4] at m
    exact m
  have h04:u c 0 4=0:=by
    have z1:=unused c 1 4 (by decide +kernel)
    have z2:=unused c 2 4 (by decide +kernel)
    have z3:=unused c 3 4 (by decide +kernel)
    have z4:=unused c 4 4 (by decide +kernel)
    have m:=PT c 1
    norm_num [dp9TailSlot2039,Fin.sum_univ_succ,z1,z2,z3,z4] at m
    exact m
  have h45:u c 4 5=0:=by
    have z0:=unused c 0 5 (by decide +kernel)
    have z1:=unused c 1 5 (by decide +kernel)
    have z2:=unused c 2 5 (by decide +kernel)
    have z3:=unused c 3 5 (by decide +kernel)
    have m:=PT c 2
    norm_num [dp9TailSlot2039,Fin.sum_univ_succ,z0,z1,z2,z3] at m
    exact m
  intro g s
  fin_cases g <;> fin_cases s <;> first | assumption | exact unused _ _ _ (by decide +kernel)

/-- e5 is the one marked-balance coordinate; true three other marked
axes and all three tail axes are slots. -/
def dp9Q7SlotCoord2039 (s:DP9Slot2039):DP9QCoord2039:=
  if h:s.val<3 then ⟨s.val,by omega⟩ else ⟨s.val+1,by omega⟩

theorem dp9Q7WeightNeZero2039 (g:DP9LocalGroup2039):dp9Q7Weight2039 g≠0:=by
  fin_cases g <;> norm_num [dp9Q7Weight2039]

theorem dp9Q7Zero2039 (u:DP9Color2039→DP9LocalGroup2039→DP9QCoord2039→ℂ)
    (unused:∀ c g s,dp9Q7Used2039 g s=false→u c g (dp9Q7SlotCoord2039 s)=0)
    (balance:∀ c g,dp9Q7Weight2039 g*(u c g 0+u c g 1+u c g 2+u c g 3)=0)
    (PB:∀ c (s:Fin 3),∑ g:DP9LocalGroup2039,dp9Q7Weight2039 g*
      u c g (dp9Q7SlotCoord2039 (dp9MarkSlot2039 s))=0)
    (PM:∀ c (s:Fin 3),∑ g:DP9LocalGroup2039,u c g (dp9Q7SlotCoord2039 (dp9MarkSlot2039 s))=0)
    (PT:∀ c (s:Fin 3),∑ g:DP9LocalGroup2039,u c g (dp9Q7SlotCoord2039 (dp9TailSlot2039 s))=0):
    ∀ c g j,u c g j=0:=by
  have z:=dp9Q7SlotsZero2039 (fun c g s=>u c g (dp9Q7SlotCoord2039 s)) unused PB PM PT
  intro c g j
  have h0:u c g 0=0:=z c g 0
  have h1:u c g 1=0:=z c g 1
  have h2:u c g 2=0:=z c g 2
  have h4:u c g 4=0:=z c g 3
  have h5:u c g 5=0:=z c g 4
  have h6:u c g 6=0:=z c g 5
  have h3:u c g 3=0:=by
    have h:=(mul_eq_zero.mp (balance c g)).resolve_left (dp9Q7WeightNeZero2039 g)
    simpa only [h0,h1,h2,zero_add] using h
  fin_cases j <;> assumption

#print axioms dp9Q7SlotsZero2039
#print axioms dp9Q7WeightNeZero2039
#print axioms dp9Q7Zero2039
end RectangularH3.FBOriginalV24
