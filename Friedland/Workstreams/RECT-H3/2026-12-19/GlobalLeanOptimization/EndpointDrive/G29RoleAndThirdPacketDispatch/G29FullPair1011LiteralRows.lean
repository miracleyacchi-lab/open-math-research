import G29FullPair1011RoleLabels
import G29FullPair1011Coverage
import G29Block01PhysicalRows

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

def axisOfSide (s : Fin 2) : Fin 75 := ⟨s.val+10,by have := s.isLt; omega⟩
def firstOfOrdinary (s : Fin 2) (i : Fin 607) : Fin 608 :=
  labOf ⟨(ordinaryRead s i).1%608,Nat.mod_lt _ (by decide)⟩
def secondOfOrdinary (s : Fin 2) (i : Fin 607) : Fin 608 :=
  labOf ⟨(ordinaryRead s i).2.1%608,Nat.mod_lt _ (by decide)⟩

def ordinaryRow (s : Fin 2) (i : Fin 607) : WideRow 608 25 47 75 :=
  ((.inl (firstOfOrdinary s i),.inl (secondOfOrdinary s i)),axis (axisOfSide s))

def sharedRow (s : Fin 2) : WideRow 608 25 47 75 :=
  ((.inl (if s=0 then 66 else 67),.inl (if s=0 then 67 else 66)),axis 10 + axis 11)

private def starPair (s : Fin 2) (i j : Fin 608) : Prop :=
  i.val = 18 + 9*s.val ∧ i.val<j.val ∧ j.val ≤ i.val+4 ∧ owner i=owner j

private instance (s : Fin 2) (i j : Fin 608) : Decidable (starPair s i j) := by
  unfold starPair
  infer_instance

private def ordLegal (s : Fin 2) (i : Fin 607) : Prop :=
  firstOfOrdinary s i = secondOfOrdinary s i ∨
  starPair s (firstOfOrdinary s i) (secondOfOrdinary s i) ∨
  starPair s (secondOfOrdinary s i) (firstOfOrdinary s i)

private instance (s : Fin 2) (i : Fin 607) : Decidable (ordLegal s i) := by
  unfold ordLegal
  infer_instance

private theorem ordCheck0 : ∀ i, ordLegal 0 i := by decide +kernel
private theorem ordCheck1 : ∀ i, ordLegal 1 i := by decide +kernel

theorem ordinary_allowed (P : ListOf 608 75) (h18 : P 18=axis 10) (h27 : P 27=axis 11)
    (s : Fin 2) (i : Fin 607) : WideBlockAllowed owner P exp01 (ordinaryRow s i) := by
  have hs : s=0 ∨ s=1 := by
    have hv := s.isLt
    by_cases h : s.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  have hh : ordLegal s i := by
    rcases hs with h|h
    · exact h.symm ▸ ordCheck0 i
    · exact h.symm ▸ ordCheck1 i
  have hP (u v : Fin 608) (h : starPair s u v) : P u=axis (axisOfSide s) := by
    rcases hs with h0|h1
    · subst s
      have hu : u=18 := Fin.ext h.1
      subst u
      exact h18
    · subst s
      have hu : u=27 := Fin.ext h.1
      subst u
      exact h27
  let j := firstOfOrdinary s i
  let k := secondOfOrdinary s i
  change j=k ∨ starPair s j k ∨ starPair s k j at hh
  change WideBlockAllowed owner P exp01 ((.inl j,.inl k),axis (axisOfSide s))
  rcases hh with h|h|h
  · rw [h]
    exact .radial _ _
  · rw [← hP j k h]
    exact .cross j k h.2.2.2 (Nat.succ_lt_succ h.2.1)
  · rw [← hP k j h]
    exact .transpose k j h.2.2.2 (Nat.succ_lt_succ h.2.1)

theorem shared_allowed (P : ListOf 608 75) (h66 : P 66=axis 10+axis 11)
    (s : Fin 2) : WideBlockAllowed owner P exp01 (sharedRow s) := by
  unfold sharedRow
  rw [← h66]
  by_cases hs : s=0
  · simp only [hs,if_true]
    exact .cross 66 67 (by decide) (by decide)
  · simp only [hs,if_false]
    exact .transpose 66 67 (by decide) (by decide)

#print axioms ordinary_allowed
#print axioms shared_allowed
end
end RectangularH3.External.G29.FullPair1011
