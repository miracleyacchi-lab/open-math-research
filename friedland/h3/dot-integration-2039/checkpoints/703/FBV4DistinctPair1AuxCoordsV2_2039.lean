import FBV4DistinctPair1Slots2039
import Mathlib.Tactic.NormNum

/- SOURCE ONLY. Literal coordinate auxiliary witnesses for one q=6
component of DISTINCT pair1. No physical rank matrix evaluated. Actual
receiver coordinate product basis is represented by exact row labels;
future proof adapters will transport these literal factors to the original
V4LocalFactors and use floor's shared group/common-open algebra. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

abbrev DP1A2039 := Fin 25
abbrev DP1B2039 := Fin 4

/-- Two disjoint actual tail axes per receiver basis column. -/
def dp1TailAxis2039 (b : DP1B2039) (t : Fin 2) : DP1A2039 :=
  ⟨6+2*b.val+t.val,by omega⟩

theorem dp1TailAxesDisjoint2039 (b b' : DP1B2039) (t t' : Fin 2)
    (eq : dp1TailAxis2039 b t=dp1TailAxis2039 b' t') : b=b' := by
  apply Fin.ext
  have h:=congrArg Fin.val eq
  change 6+2*b.val+t.val=6+2*b'.val+t'.val at h
  omega

def dp1SlotAxis2039 (b : DP1B2039) (s : DP1Slot2039) : DP1A2039 :=
  if h:s.val<3 then ⟨2+s.val,by omega⟩
  else dp1TailAxis2039 b ⟨s.val-3,by omega⟩

def dp1QAxis2039 (b : DP1B2039) (j : DP1QCoord2039) : DP1A2039 :=
  if h:j.val<4 then ⟨2+j.val,by omega⟩
  else dp1TailAxis2039 b ⟨j.val-4,by omega⟩

theorem dp1QAxisSlot2039 (b : DP1B2039) (s : DP1Slot2039) :
    dp1QAxis2039 b (dp1SlotCoord2039 s)=dp1SlotAxis2039 b s := by
  fin_cases s <;> rfl

variable {K : Type*} [Field K]

def dp1ABasis2039 (i j : DP1A2039) : K := if j=i then 1 else 0

/-- Actual group mark sum e1+e2+e3+e4+e5 (mark owner1 included). -/
def dp1MarkSum2039 (i : DP1A2039) : K :=
  if 1≤i.val ∧ i.val≤5 then 1 else 0

/-- Literal nonleader row h_s for every unselected slot; one actual leader
per group equals marked sum minus the actual nonleader rows. -/
def dp1AuxX2039 (b : DP1B2039) : DP1Label2039→DP1A2039→K
  | .inl u=>fun a=>dp1ABasis2039 (dp1SlotAxis2039 b u.2.val) a
  | .inr g=>fun a=>dp1MarkSum2039 a-
      ∑ s:DP1Unused2039 g,dp1ABasis2039 (dp1SlotAxis2039 b s.val) a

/-- The actual tail-sum-zero constraint, with marked sums literal. -/
theorem dp1AuxGroupSum2039 (b : DP1B2039) (g : DP1Group2039) (a : DP1A2039) :
    (∑ s:DP1Unused2039 g,dp1AuxX2039 (K:=K) b (.inl ⟨g,s⟩) a)+
      dp1AuxX2039 b (.inr g) a=dp1MarkSum2039 a := by
  simp only [dp1AuxX2039]
  ring

theorem dp1AuxGroupTailSum2039 (b : DP1B2039) (g : DP1Group2039) (a : DP1A2039)
    (tail:6≤a.val) :
    (∑ s:DP1Unused2039 g,dp1AuxX2039 (K:=K) b (.inl ⟨g,s⟩) a)+
      dp1AuxX2039 b (.inr g) a=0 := by
  rw [dp1AuxGroupSum2039]
  unfold dp1MarkSum2039
  exact if_neg (by omega)

theorem dp1AuxGroupMarkSum2039 (b : DP1B2039) (g : DP1Group2039) (a : DP1A2039)
    (lo:1≤a.val) (hi:a.val≤5) :
    (∑ s:DP1Unused2039 g,dp1AuxX2039 (K:=K) b (.inl ⟨g,s⟩) a)+
      dp1AuxX2039 b (.inr g) a=1 := by
  rw [dp1AuxGroupSum2039]
  unfold dp1MarkSum2039
  exact if_pos ⟨lo,hi⟩

/-- Actual source B factors: group constant ordinary coordinates, but
individual marked α_l retained independently. -/
def dp1AuxY2039 (alpha : DP1Label2039→K) (l : DP1Label2039) (j : DP1B2039) : K :=
  if j.val=0 then alpha l else
    if j.val=(dp1Color2039 (dp1GroupOf2039 l)).val+1 then 1 else 0

theorem dp1AuxYMark2039 (alpha : DP1Label2039→K) (l : DP1Label2039) :
    dp1AuxY2039 alpha l 0=alpha l := by
  rfl

theorem dp1AuxYOrd2039 (alpha : DP1Label2039→K) (l : DP1Label2039) (c : DP1Color2039) :
    dp1AuxY2039 alpha l ⟨c.val+1,by omega⟩=
      if dp1Color2039 (dp1GroupOf2039 l)=c then 1 else 0 := by
  unfold dp1AuxY2039
  rw [if_neg (show ¬ c.val+1=0 by omega)]
  have eq : c.val+1=(dp1Color2039 (dp1GroupOf2039 l)).val+1 ↔
      dp1Color2039 (dp1GroupOf2039 l)=c:=by
    constructor
    · intro h
      apply Fin.ext
      omega
    · intro h
      rw [h]
  change (if c.val+1=(dp1Color2039 (dp1GroupOf2039 l)).val+1 then (1:K) else 0)=
    if dp1Color2039 (dp1GroupOf2039 l)=c then 1 else 0
  exact if_congr eq rfl rfl

/-- Receiver's *actual* B basis g0=f0−f1−f2−f3, g1=f1, g2=f2, g3=f3. -/
def dp1ReceiverG2039 (b j : DP1B2039) : K :=
  if b=0 then (if j=0 then 1 else -1) else if j=b then 1 else 0

theorem dp1ReceiverMarkSum2039 (j : DP1B2039) :
    dp1ReceiverG2039 (K:=K) 0 j+dp1ReceiverG2039 1 j+
      dp1ReceiverG2039 2 j+dp1ReceiverG2039 3 j=if j=0 then 1 else 0 := by
  fin_cases j <;> norm_num [dp1ReceiverG2039,Fin.ext_iff]

/-- Actual ordinary receiver product basis labels except e1⊗g0. All R_b
exclude e0 and Q_b=(e2..e5)+two own tail axes, include e1. The literal
fixed receiver mark e1⊗f0 replaces the omitted product. -/
abbrev DP1ReceiverLabel2039 := {q : DP1B2039×DP1A2039 //
  q.2.val≠0 ∧ ¬(2≤q.2.val ∧ q.2.val≤5) ∧
  q.2≠dp1TailAxis2039 q.1 0 ∧ q.2≠dp1TailAxis2039 q.1 1 ∧
  ¬(q.1.val=0 ∧ q.2.val=1)}

theorem dp1ReceiverCard2039 : Fintype.card DP1ReceiverLabel2039=71 := by
  decide +kernel

def dp1ReceiverX2039 (q : DP1ReceiverLabel2039) : DP1A2039→K :=
  dp1ABasis2039 q.val.2

def dp1ReceiverY2039 (q : DP1ReceiverLabel2039) : DP1B2039→K :=
  dp1ReceiverG2039 q.val.1

#print axioms dp1TailAxesDisjoint2039
#print axioms dp1QAxisSlot2039
#print axioms dp1AuxGroupSum2039
#print axioms dp1AuxGroupTailSum2039
#print axioms dp1AuxGroupMarkSum2039
#print axioms dp1AuxYMark2039
#print axioms dp1AuxYOrd2039
#print axioms dp1ReceiverMarkSum2039
#print axioms dp1ReceiverCard2039
end RectangularH3.FBOriginalV24
