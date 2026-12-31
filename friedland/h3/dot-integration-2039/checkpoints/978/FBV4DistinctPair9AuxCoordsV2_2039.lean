import FBV4DistinctPair9SlotsV2_2039
import Mathlib.Tactic.NormNum

/- SOURCE ONLY. Literal coordinate auxiliary witnesses for q6/q7 components of DISTINCT pair9. No physical rank matrix evaluated. Actual
receiver coordinate product basis is represented by exact row labels;
future proof adapters will transport these literal factors to the original
V4LocalFactors and use floor's shared group/common-open algebra. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

abbrev DP9A2039 := Fin 27
abbrev DP9B2039 := Fin 4

def dp9TailCount2039 (b:DP9B2039):Nat:=if b=0 then 3 else 2
abbrev DP9TailPart2039 (b:DP9B2039):=Fin (dp9TailCount2039 b)
abbrev DP9QCoord2039 (b:DP9B2039):=Fin (4+dp9TailCount2039 b)
def dp9MomentCount2039 (b:DP9B2039):Nat:=if b=0 then 9 else 5
abbrev DP9MomentSlot2039 (b:DP9B2039):=Fin (dp9MomentCount2039 b)

def dp9TailAxis2039 (b:DP9B2039) (t:DP9TailPart2039 b):DP9A2039:=
  ⟨if b=0 then 6+t.val else 7+2*b.val+t.val,by
    have h:=t.isLt
    have hb0:=b.isLt
    by_cases hb:b=0
    · rw [if_pos hb]
      simp [dp9TailCount2039,hb] at h
      omega
    · rw [if_neg hb]
      simp [dp9TailCount2039,hb] at h
      omega⟩

def dp9QAxis2039 (b:DP9B2039) (j:DP9QCoord2039 b):DP9A2039:=
  if h:j.val<4 then ⟨2+j.val,by omega⟩
  else dp9TailAxis2039 b ⟨j.val-4,by have hj:=j.isLt;omega⟩

theorem dp9QAxisInjective2039 : ∀ b:DP9B2039,∀i j:DP9QCoord2039 b,
    dp9QAxis2039 b i=dp9QAxis2039 b j→i=j:=by
  decide +kernel

theorem dp9OtherTailNotQ2039 : ∀ (b b':DP9B2039) (t:DP9TailPart2039 b),
    b≠b'→∀ j:DP9QCoord2039 b',dp9QAxis2039 b' j≠dp9TailAxis2039 b t:=by
  decide +kernel

def dp9SlotCoord2039 (b:DP9B2039) (s:DP9MomentSlot2039 b):DP9QCoord2039 b:=
  let n:=if s.val<3 then s.val
    else if s.val<3+dp9TailCount2039 b then s.val+1 else s.val-6
  ⟨n%(4+dp9TailCount2039 b),Nat.mod_lt _ (by omega)⟩

def dp9SourceMomentAxis2039 (b:DP9B2039) (s:DP9MomentSlot2039 b):DP9A2039:=
  if h:s.val<3 then ⟨2+s.val,by omega⟩ else 1

def dp9AuxRowCoord2039 (b:DP9B2039) (u:DP9Nonleader2039):DP9QCoord2039 b:=
  ⟨(if b=0 then (dp9Q7RowCoord2039 u).val
       else (dp9Q6SlotCoord2039 u.2.val).val)%(4+dp9TailCount2039 b),
    Nat.mod_lt _ (by omega)⟩

theorem dp9AuxCoordQ7Read2039 (u:DP9Nonleader2039):
    dp9AuxRowCoord2039 0 u=dp9Q7RowCoord2039 u:=by
  apply Fin.ext
  change (dp9Q7RowCoord2039 u).val%7=(dp9Q7RowCoord2039 u).val
  exact Nat.mod_eq_of_lt (dp9Q7RowCoord2039 u).isLt

theorem dp9AuxCoordQ6Read2039 : ∀ (b:DP9B2039) (u:DP9Nonleader2039),
    b≠0→(dp9AuxRowCoord2039 b u).val=(dp9Q6SlotCoord2039 u.2.val).val:=by
  decide +kernel

variable {K : Type*} [Field K]

def dp9ABasis2039 (i j:DP9A2039):K:=if j=i then 1 else 0

def dp9AuxLambda2039 (b:DP9B2039) (g:DP9Group2039):K:=
  if b=0 then
    if g.2=2 then 2 else if g.2=3 then 3 else 1
  else 1

def dp9MarkSum2039 (b:DP9B2039) (g:DP9Group2039) (i:DP9A2039):K:=
  if i.val=1 then 1 else
    if 2≤i.val ∧ i.val≤5 then dp9AuxLambda2039 b g else 0

def dp9AuxX2039 (b:DP9B2039):DP9Label2039→DP9A2039→K
  | .inl u=>fun a=>dp9ABasis2039 (dp9QAxis2039 b (dp9AuxRowCoord2039 b u)) a
  | .inr g=>fun a=>dp9MarkSum2039 b g a-
      ∑ s:DP9Unused2039 g,dp9ABasis2039 (dp9QAxis2039 b (dp9AuxRowCoord2039 b ⟨g,s⟩)) a

theorem dp9AuxGroupSum2039 (b:DP9B2039) (g:DP9Group2039) (a:DP9A2039):
    (∑ s:DP9Unused2039 g,dp9AuxX2039 (K:=K) b (.inl ⟨g,s⟩) a)+
      dp9AuxX2039 b (.inr g) a=dp9MarkSum2039 b g a:=by
  simp only [dp9AuxX2039]
  ring

theorem dp9AuxGroupTailSum2039 (b:DP9B2039) (g:DP9Group2039) (a:DP9A2039)
    (tail:6≤a.val):
    (∑ s:DP9Unused2039 g,dp9AuxX2039 (K:=K) b (.inl ⟨g,s⟩) a)+
      dp9AuxX2039 b (.inr g) a=0:=by
  rw [dp9AuxGroupSum2039]
  unfold dp9MarkSum2039
  rw [if_neg (show a.val≠1 by omega),if_neg (show ¬(2≤a.val ∧ a.val≤5) by omega)]

def dp9AuxY2039 (alpha : DP9Label2039→K) (l : DP9Label2039) (j : DP9B2039) : K :=
  if j.val=0 then alpha l else
    if j.val=(dp9Color2039 (dp9GroupOf2039 l)).val+1 then 1 else 0

theorem dp9AuxYMark2039 (alpha : DP9Label2039→K) (l : DP9Label2039) :
    dp9AuxY2039 alpha l 0=alpha l := by
  rfl

theorem dp9AuxYOrd2039 (alpha : DP9Label2039→K) (l : DP9Label2039) (c : DP9Color2039) :
    dp9AuxY2039 alpha l ⟨c.val+1,by omega⟩=
      if dp9Color2039 (dp9GroupOf2039 l)=c then 1 else 0 := by
  unfold dp9AuxY2039
  rw [if_neg (show ¬ c.val+1=0 by omega)]
  have eq : c.val+1=(dp9Color2039 (dp9GroupOf2039 l)).val+1 ↔
      dp9Color2039 (dp9GroupOf2039 l)=c:=by
    constructor
    · intro h
      apply Fin.ext
      omega
    · intro h
      rw [h]
  change (if c.val+1=(dp9Color2039 (dp9GroupOf2039 l)).val+1 then (1:K) else 0)=
    if dp9Color2039 (dp9GroupOf2039 l)=c then 1 else 0
  exact if_congr eq rfl rfl

def dp9ReceiverG2039 (b j : DP9B2039) : K :=
  if b=0 then (if j=0 then 1 else -1) else if j=b then 1 else 0

theorem dp9ReceiverMarkSum2039 (j : DP9B2039) :
    dp9ReceiverG2039 (K:=K) 0 j+dp9ReceiverG2039 1 j+
      dp9ReceiverG2039 2 j+dp9ReceiverG2039 3 j=if j=0 then 1 else 0 := by
  fin_cases j <;> norm_num [dp9ReceiverG2039,Fin.ext_iff]

abbrev DP9ReceiverLabel2039:={q:DP9B2039×DP9A2039 //
  q.2.val≠0 ∧ (∀j:DP9QCoord2039 q.1,dp9QAxis2039 q.1 j≠q.2) ∧
    ¬(q.1.val=0 ∧ q.2.val=1)}

theorem dp9ReceiverCard2039:Fintype.card DP9ReceiverLabel2039=78:=by
  decide +kernel

def dp9ReceiverX2039 (q:DP9ReceiverLabel2039):DP9A2039→K:=dp9ABasis2039 q.val.2
def dp9ReceiverY2039 (q:DP9ReceiverLabel2039):DP9B2039→K:=dp9ReceiverG2039 q.val.1

#print axioms dp9QAxisInjective2039
#print axioms dp9OtherTailNotQ2039
#print axioms dp9AuxCoordQ7Read2039
#print axioms dp9AuxCoordQ6Read2039
#print axioms dp9AuxGroupSum2039
#print axioms dp9AuxGroupTailSum2039
#print axioms dp9AuxYMark2039
#print axioms dp9AuxYOrd2039
#print axioms dp9ReceiverMarkSum2039
#print axioms dp9ReceiverCard2039
end RectangularH3.FBOriginalV24
