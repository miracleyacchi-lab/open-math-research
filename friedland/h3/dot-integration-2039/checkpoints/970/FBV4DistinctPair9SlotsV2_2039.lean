import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev DP9Color2039 := Fin 3
abbrev DP9Kind2039 := Fin 5
abbrev DP9Group2039 := DP9Color2039×DP9Kind2039
abbrev DP9Slot2039 := Fin 5
abbrev DP9Q6Coord2039 := Fin 6
abbrev DP9Q7Coord2039 := Fin 7

def dp9Color2039 (g:DP9Group2039):DP9Color2039:=g.1
def dp9Size2039 (g:DP9Group2039):Nat:=if g.2=4 then 6 else 5

/-- Exact Q6 residual allocation, also determines the physical label count. -/
def dp9Used2039 (g:DP9Group2039) (s:DP9Slot2039):Bool:=
  decide (g.2≠4 ∧ s=g.2)

theorem dp9UsedUnique2039 : ∀ (g h:DP9Group2039) (s:DP9Slot2039),
    dp9Color2039 g=dp9Color2039 h → dp9Used2039 g s=true →
    dp9Used2039 h s=true → g=h:=by
  decide +kernel

theorem dp9UsedCount2039 : ∀ g:DP9Group2039,
    (Finset.univ.filter (fun s:DP9Slot2039=>dp9Used2039 g s=true)).card=6-dp9Size2039 g:=by
  decide +kernel

abbrev DP9Unused2039 (g:DP9Group2039):={s:DP9Slot2039 // dp9Used2039 g s=false}
abbrev DP9Nonleader2039:=Σg:DP9Group2039,DP9Unused2039 g
abbrev DP9Label2039:=DP9Nonleader2039⊕DP9Group2039

theorem dp9NonleaderCard2039:Fintype.card DP9Nonleader2039=63:=by
  decide +kernel
theorem dp9LabelCard2039:Fintype.card DP9Label2039=78:=by
  decide +kernel

def dp9GroupOf2039 : DP9Label2039→DP9Group2039
  | .inl u=>u.1
  | .inr g=>g

def dp9Q6SlotCoord2039 (s:DP9Slot2039):DP9Q6Coord2039:=
  if h:s.val<3 then ⟨s.val,by omega⟩ else ⟨s.val+1,by omega⟩

/-- Exact Q7 auxiliary nonleader rows. Ordinal is among the real unused Q6
slots; these are the same actual physical labels throughout. -/
def dp9UnusedOrdinal2039 (u:DP9Nonleader2039):Nat:=
  u.2.val.val-(if u.1.2≠4 ∧ u.1.2.val<u.2.val.val then 1 else 0)

theorem dp9UnusedOrdinalBound2039 : ∀u:DP9Nonleader2039,
    dp9UnusedOrdinal2039 u < (if u.1.2=4 then 5 else 4):=by
  decide +kernel

def dp9Q7RowCoord2039 (u:DP9Nonleader2039):DP9Q7Coord2039:=
  let k:=u.1.2.val
  let n:=dp9UnusedOrdinal2039 u
  let z:=if k=0 then (if n<3 then n else 6)
    else if k=4 then (if n<3 then n else n+1)
    else if n<3 then n+4 else if k=1 then 2 else if k=2 then 1 else 0
  ⟨z%7,Nat.mod_lt _ (by decide)⟩

def dp9Q7Kill2039 (g:DP9Group2039) (j:DP9Q7Coord2039):Bool:=
  if g.2=0 then decide (j.val<3 ∨ j=6)
  else if g.2=4 then decide (j.val<3 ∨ j=4 ∨ j=5)
  else if g.2=1 then decide (4≤j.val ∨ j=2)
  else if g.2=2 then decide (4≤j.val ∨ j=1)
  else decide (4≤j.val ∨ j=0)

theorem dp9Q7CoordCover2039 : ∀ (g:DP9Group2039) (j:DP9Q7Coord2039),
    dp9Q7Kill2039 g j=true →
      ∃ s:DP9Unused2039 g,dp9Q7RowCoord2039 ⟨g,s⟩=j:=by
  decide +kernel

def dp9Lambda2039 (g:DP9Group2039):ℂ:=
  if g.2=2 then 2 else if g.2=3 then 3 else 1

def dp9MarkCoord2039 (s:Fin 3):DP9Q7Coord2039:=⟨s.val,by omega⟩
def dp9TailCoord2039 (s:Fin 3):DP9Q7Coord2039:=⟨s.val+4,by omega⟩

def dp9TailOwner2039 (s:Fin 3):DP9Kind2039:=if s=2 then 4 else 0
def dp9MarkOwnerA2039 (s:Fin 3):DP9Kind2039:=if s=2 then 2 else 1
def dp9MarkOwnerB2039 (s:Fin 3):DP9Kind2039:=if s=0 then 2 else 3

theorem dp9TailKillOther2039 : ∀ (c:DP9Color2039) (k:DP9Kind2039) (s:Fin 3),
    k≠dp9TailOwner2039 s→dp9Q7Kill2039 (c,k) (dp9TailCoord2039 s)=true:=by
  decide +kernel

theorem dp9MarkKillOther2039 : ∀ (c:DP9Color2039) (k:DP9Kind2039) (s:Fin 3),
    k≠dp9MarkOwnerA2039 s→k≠dp9MarkOwnerB2039 s→
      dp9Q7Kill2039 (c,k) (dp9MarkCoord2039 s)=true:=by
  decide +kernel

theorem dp9MarkOwnersNe2039 : ∀s:Fin 3,
    dp9MarkOwnerA2039 s≠dp9MarkOwnerB2039 s:=by
  decide +kernel

theorem dp9LambdaNe2039 (c:DP9Color2039) (s:Fin 3):
    dp9Lambda2039 (c,dp9MarkOwnerA2039 s)≠dp9Lambda2039 (c,dp9MarkOwnerB2039 s):=by
  have cases : ∀t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide +kernel
  rcases cases s with h | h | h
  · subst s
    change (1 : ℂ) ≠ 2
    norm_num
  · subst s
    change (1 : ℂ) ≠ 3
    norm_num
  · subst s
    change (2 : ℂ) ≠ 3
    norm_num

theorem dp9ColorSumRead2039 (x:DP9Group2039→ℂ) (c:DP9Color2039):
    (∑g:DP9Group2039,if dp9Color2039 g=c then x g else 0)=∑k:DP9Kind2039,x (c,k):=by
  classical
  rw [Fintype.sum_prod_type,Finset.sum_eq_single c]
  · simp [dp9Color2039]
  · intro c' _ ne
    simp [dp9Color2039,ne]
  · simp

theorem dp9TwoKindSum2039 (x:DP9Kind2039→ℂ) (a b:DP9Kind2039) (ne:a≠b)
    (hz:∀k,k≠a→k≠b→x k=0):
    (∑k:DP9Kind2039,x k)=x a+x b:=by
  classical
  calc
    _=∑k∈({a,b}:Finset DP9Kind2039),x k:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hn
      exact hz k (fun he=>hn (by simp [he])) (fun he=>hn (by simp [he]))
    _=_:=by simp [ne]

/-- Pair9 exceptional q7 scalar vanishing. Every equation is derived from
actual O, PB, PT, and (after the other b vanish) actual PM. -/
theorem dp9Q7Zero2039 (u:DP9Group2039→DP9Q7Coord2039→ℂ)
    (zeroKill:∀g j,dp9Q7Kill2039 g j=true→u g j=0)
    (balance:∀g,u g 0+u g 1+u g 2+u g 3=0)
    (tailMom:∀c (s:Fin 3),(∑g:DP9Group2039,
      if dp9Color2039 g=c then u g (dp9TailCoord2039 s) else 0)=0)
    (markMom:∀c (s:Fin 3),(∑g:DP9Group2039,
      if dp9Color2039 g=c then u g (dp9MarkCoord2039 s) else 0)=0)
    (weightedMom:∀c (s:Fin 3),(∑g:DP9Group2039,
      if dp9Color2039 g=c then dp9Lambda2039 g*u g (dp9MarkCoord2039 s) else 0)=0):
    ∀g j,u g j=0:=by
  classical
  have tailAt (c:DP9Color2039) (s:Fin 3):u (c,dp9TailOwner2039 s) (dp9TailCoord2039 s)=0:=by
    have h:=tailMom c s
    rw [dp9ColorSumRead2039] at h
    rw [Finset.sum_eq_single (dp9TailOwner2039 s)] at h
    · exact h
    · intro k _ hk
      exact zeroKill (c,k) _ (dp9TailKillOther2039 c k s hk)
    · simp
  have tailAll (c:DP9Color2039) (k:DP9Kind2039) (s:Fin 3):
      u (c,k) (dp9TailCoord2039 s)=0:=by
    by_cases h:k=dp9TailOwner2039 s
    · rw [h]
      exact tailAt c s
    · exact zeroKill (c,k) _ (dp9TailKillOther2039 c k s h)
  have pairMark (c:DP9Color2039) (s:Fin 3):
      u (c,dp9MarkOwnerA2039 s) (dp9MarkCoord2039 s)=0 ∧
      u (c,dp9MarkOwnerB2039 s) (dp9MarkCoord2039 s)=0:=by
    let a:=dp9MarkOwnerA2039 s
    let b:=dp9MarkOwnerB2039 s
    let x:DP9Kind2039→ℂ:=fun k=>u (c,k) (dp9MarkCoord2039 s)
    have ne:a≠b:=dp9MarkOwnersNe2039 s
    have zero (k:DP9Kind2039) (ha:k≠a) (hb:k≠b):x k=0:=
      zeroKill (c,k) _ (dp9MarkKillOther2039 c k s ha hb)
    have h1:=markMom c s
    rw [dp9ColorSumRead2039] at h1
    change (∑k:DP9Kind2039,x k)=0 at h1
    rw [dp9TwoKindSum2039 x a b ne zero] at h1
    have h2:=weightedMom c s
    rw [dp9ColorSumRead2039] at h2
    change (∑k:DP9Kind2039,dp9Lambda2039 (c,k)*x k)=0 at h2
    have weightedZero (k:DP9Kind2039) (ha:k≠a) (hb:k≠b):
        dp9Lambda2039 (c,k)*x k=0:=by rw [zero k ha hb,mul_zero]
    rw [dp9TwoKindSum2039 _ a b ne weightedZero] at h2
    have nz:dp9Lambda2039 (c,a)-dp9Lambda2039 (c,b)≠0:=
      sub_ne_zero.mpr (dp9LambdaNe2039 c s)
    have hz:(dp9Lambda2039 (c,a)-dp9Lambda2039 (c,b))*x a=0:=by
      calc
        _=(dp9Lambda2039 (c,a)*x a+dp9Lambda2039 (c,b)*x b)-
            dp9Lambda2039 (c,b)*(x a+x b):=by ring
        _=0:=by rw [h2,h1,mul_zero,sub_zero]
    have za:x a=0:=(mul_eq_zero.mp hz).resolve_left nz
    have zb:x b=0:=by simpa only [za,zero_add] using h1
    exact ⟨za,zb⟩
  have markAll (c:DP9Color2039) (k:DP9Kind2039) (s:Fin 3):
      u (c,k) (dp9MarkCoord2039 s)=0:=by
    by_cases ha:k=dp9MarkOwnerA2039 s
    · rw [ha]
      exact (pairMark c s).1
    · by_cases hb:k=dp9MarkOwnerB2039 s
      · rw [hb]
        exact (pairMark c s).2
      · exact zeroKill (c,k) _ (dp9MarkKillOther2039 c k s ha hb)
  intro g j
  rcases g with ⟨c,k⟩
  have z0:u (c,k) 0=0:=markAll c k 0
  have z1:u (c,k) 1=0:=markAll c k 1
  have z2:u (c,k) 2=0:=markAll c k 2
  have z3:u (c,k) 3=0:=by
    have h:=balance (c,k)
    rw [z0,z1,z2] at h
    simpa using h
  have z4:u (c,k) 4=0:=tailAll c k 0
  have z5:u (c,k) 5=0:=tailAll c k 1
  have z6:u (c,k) 6=0:=tailAll c k 2
  fin_cases j <;> assumption

/-- The projected actual PB/PT scalar moments at the explicit auxiliary
sample. O kills all unselected slots. Each (color,slot) pair has at most
one selected group, so its real moment kills that remaining slot. -/
theorem dp9SlotsZero2039 {K : Type*} [Field K]
    (v : DP9Group2039 → DP9Slot2039 → K)
    (zeroUnused : ∀ g s,dp9Used2039 g s=false→v g s=0)
    (moments : ∀ c : DP9Color2039, ∀ s,
      (∑ g : DP9Group2039, if dp9Color2039 g=c then v g s else 0)=0) :
    ∀ g s,v g s=0 := by
  classical
  intro g s
  by_cases hg:dp9Used2039 g s=true
  · have read : (∑ h:DP9Group2039,if dp9Color2039 h=dp9Color2039 g then v h s else 0)=v g s:=by
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne
        by_cases hc:dp9Color2039 h=dp9Color2039 g
        · rw [if_pos hc]
          apply zeroUnused
          cases hh:dp9Used2039 h s with
          | false=>rfl
          | true=>exact False.elim (hne (dp9UsedUnique2039 h g s hc hh hg))
        · simp [hc]
      · simp
    have hz:=moments (dp9Color2039 g) s
    rw [read] at hz
    exact hz
  · apply zeroUnused
    cases h:dp9Used2039 g s with
    | false=>rfl
    | true=>exact False.elim (hg h)

/-- All six coordinates in Q_b vanish: O also annihilates the true marked
sum e2+e3+e4+e5. No artificial fourth independent PB equation assumed. -/
theorem dp9Q6Zero2039 {K : Type*} [Field K]
    (u : DP9Group2039→DP9Q6Coord2039→K)
    (zeroUnused : ∀ g s,dp9Used2039 g s=false→u g (dp9Q6SlotCoord2039 s)=0)
    (balance : ∀ g,u g 0+u g 1+u g 2+u g 3=0)
    (moments : ∀ c : DP9Color2039, ∀ s,
      (∑ g:DP9Group2039,if dp9Color2039 g=c then u g (dp9Q6SlotCoord2039 s) else 0)=0) :
    ∀ g j,u g j=0 := by
  have hs:=dp9SlotsZero2039 (fun g s=>u g (dp9Q6SlotCoord2039 s)) zeroUnused moments
  intro g j
  have h0:u g 0=0:=hs g 0
  have h1:u g 1=0:=hs g 1
  have h2:u g 2=0:=hs g 2
  have h4:u g 4=0:=hs g 3
  have h5:u g 5=0:=hs g 4
  have h3:u g 3=0:=by
    have h:=balance g
    rw [h0,h1,h2] at h
    simpa using h
  fin_cases j <;> assumption

#print axioms dp9SlotsZero2039
#print axioms dp9Q6Zero2039
#print axioms dp9UsedUnique2039
#print axioms dp9UsedCount2039
#print axioms dp9NonleaderCard2039
#print axioms dp9LabelCard2039
#print axioms dp9UnusedOrdinalBound2039
#print axioms dp9Q7CoordCover2039
#print axioms dp9LambdaNe2039
#print axioms dp9Q7Zero2039
end RectangularH3.FBOriginalV24
