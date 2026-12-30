import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/- SOURCE ONLY. Exact pair1 q=6 auxiliary slot combinatorics from independent
math PASS distinct marked1/9. This is finite coordinate elimination, not a
rank scan or actual local witness yet. It uses no geometry of SAME0/8 or QR. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

abbrev DP1Group2039 := Fin 14
abbrev DP1Slot2039 := Fin 5
abbrev DP1Color2039 := Fin 3
abbrev DP1QCoord2039 := Fin 6

/-- Group size schedule: 4,5,5,5,5,4,5,5,5,5,5,6,6,6. -/
def dp1Size2039 (g : DP1Group2039) : Nat :=
  if g.val=0 ∨ g.val=5 then 4 else if 11≤g.val then 6 else 5

/-- Auxiliary color schedule for injectivity, NOT the A0-rank auxiliary
color allocation. Both vary in the same physical parameter family. -/
def dp1Color2039 (g : DP1Group2039) : DP1Color2039 :=
  if g.val≤3 then 0 else if 5≤g.val ∧ g.val≤8 then 1 else 2

/-- Exact selected residual slots S_g, three capacities 5,5,3. -/
def dp1Used2039 (g : DP1Group2039) (s : DP1Slot2039) : Bool :=
  if g.val=0 ∨ g.val=5 then decide (s.val=0 ∨ s.val=1)
  else if g.val=1 ∨ g.val=6 ∨ g.val=10 then decide (s.val=2)
  else if g.val=2 ∨ g.val=7 then decide (s.val=3)
  else if g.val=3 ∨ g.val=8 then decide (s.val=4)
  else if g.val=4 then decide (s.val=0)
  else if g.val=9 then decide (s.val=1)
  else false

/-- Only the literal finite slot schedule, no matrix/rank computation. -/
theorem dp1UsedUnique2039 : ∀ (g h : DP1Group2039) (s : DP1Slot2039),
    dp1Color2039 g=dp1Color2039 h → dp1Used2039 g s=true → dp1Used2039 h s=true → g=h := by
  decide +kernel

theorem dp1UsedCount2039 : ∀ g : DP1Group2039,
    (Finset.univ.filter (fun s : DP1Slot2039=>dp1Used2039 g s=true)).card=6-dp1Size2039 g := by
  decide +kernel

abbrev DP1Unused2039 (g : DP1Group2039) := {s : DP1Slot2039 // dp1Used2039 g s=false}
abbrev DP1Nonleader2039 := Σ g : DP1Group2039, DP1Unused2039 g
abbrev DP1Label2039 := DP1Nonleader2039 ⊕ DP1Group2039

/-- Reindex sizes for true source ordinary labels, not extra copies. -/
theorem dp1NonleaderCard2039 : Fintype.card DP1Nonleader2039=57 := by
  decide +kernel

theorem dp1LabelCard2039 : Fintype.card DP1Label2039=71 := by
  decide +kernel

/-- One group coordinate per physical source label. -/
def dp1GroupOf2039 : DP1Label2039 → DP1Group2039
  | .inl u=>u.1
  | .inr g=>g

/-- Marked slots e2,e3,e4 and two genuine tail axes in Q_b; e5 is
controlled by the marked-sum relation. -/
def dp1SlotCoord2039 (s : DP1Slot2039) : DP1QCoord2039 :=
  if h:s.val<3 then ⟨s.val,by omega⟩ else ⟨s.val+1,by omega⟩

/-- The projected actual PB/PT scalar moments at the explicit auxiliary
sample. O kills all unselected slots. Each (color,slot) pair has at most
one selected group, so its real moment kills that remaining slot. -/
theorem dp1SlotsZero2039 {K : Type*} [Field K]
    (v : DP1Group2039 → DP1Slot2039 → K)
    (zeroUnused : ∀ g s,dp1Used2039 g s=false→v g s=0)
    (moments : ∀ c : DP1Color2039, ∀ s,
      (∑ g : DP1Group2039, if dp1Color2039 g=c then v g s else 0)=0) :
    ∀ g s,v g s=0 := by
  classical
  intro g s
  by_cases hg:dp1Used2039 g s=true
  · have read : (∑ h:DP1Group2039,if dp1Color2039 h=dp1Color2039 g then v h s else 0)=v g s:=by
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne
        by_cases hc:dp1Color2039 h=dp1Color2039 g
        · rw [if_pos hc]
          apply zeroUnused
          cases hh:dp1Used2039 h s with
          | false=>rfl
          | true=>exact False.elim (hne (dp1UsedUnique2039 h g s hc hh hg))
        · simp [hc]
      · simp
    have hz:=moments (dp1Color2039 g) s
    rw [read] at hz
    exact hz
  · apply zeroUnused
    cases h:dp1Used2039 g s with
    | false=>rfl
    | true=>exact False.elim (hg h)

/-- All six coordinates in Q_b vanish: O also annihilates the true marked
sum e2+e3+e4+e5. No artificial fourth independent PB equation assumed. -/
theorem dp1Q6Zero2039 {K : Type*} [Field K]
    (u : DP1Group2039→DP1QCoord2039→K)
    (zeroUnused : ∀ g s,dp1Used2039 g s=false→u g (dp1SlotCoord2039 s)=0)
    (balance : ∀ g,u g 0+u g 1+u g 2+u g 3=0)
    (moments : ∀ c : DP1Color2039, ∀ s,
      (∑ g:DP1Group2039,if dp1Color2039 g=c then u g (dp1SlotCoord2039 s) else 0)=0) :
    ∀ g j,u g j=0 := by
  have hs:=dp1SlotsZero2039 (fun g s=>u g (dp1SlotCoord2039 s)) zeroUnused moments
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

#print axioms dp1UsedUnique2039
#print axioms dp1UsedCount2039
#print axioms dp1NonleaderCard2039
#print axioms dp1LabelCard2039
#print axioms dp1SlotsZero2039
#print axioms dp1Q6Zero2039
end RectangularH3.FBOriginalV24
