import FAV24SpecialMixedRates2039
import FAV24SpecialRateLemmas2039
import FAV24SpecialCorrectionChart2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r} (R : SpecialMixedRates2039 D H)

/-- Exact ordered special class data in the genuine mixed chart. The
nondeleted same-group cases are precisely equal-velocity retained pairs
or original normal-label pairs. The latter are removed from special
leading columns by the common normal α shift. -/
structure OrderedSpecialData2039 where
  deleted : D.Pair→Bool
  color : Fin r→Fin a
  deletedNe : ∀q,deleted q=true→D.l q≠D.u q
  deletedGroup : ∀q,deleted q=true→R.group (D.l q)=R.group (D.u q)
  deletedAlpha : ∀q,deleted q=true→R.α c (D.l q)≠R.α c (D.u q)
  deletedRate : ∀q,deleted q=true→min (R.α c (D.l q)) (R.α c (D.u q))≤min (R.β c (D.l q)) (R.β c (D.u q))
  deletedAway : ∀q,deleted q=true→
    (color (D.l q)≠D.owner (D.l q) ∧ color (D.l q)≠D.next (D.owner (D.l q))) ∧
    (color (D.u q)≠D.owner (D.l q) ∧ color (D.u q)≠D.next (D.owner (D.l q)))
  deletedVel : ∀q,deleted q=true→
    (∀i,R.vel c (D.l q) i=if i=color (D.l q) then 1 else 0) ∧
    (∀i,R.vel c (D.u q) i=if i=color (D.u q) then 1 else 0)
  keptGroup : ∀q,deleted q=false→R.group (D.l q)=R.group (D.u q)→
    (R.α c (D.l q)=R.α c (D.u q) ∧ R.vel c (D.l q)=R.vel c (D.u q)) ∨
    (R.normal (D.l q)=true ∧ R.normal (D.u q)=true)

namespace OrderedSpecialData2039
variable {R} (E : OrderedSpecialData2039 (c:=c) R)
abbrev S := {q:D.Pair//E.deleted q=true}
def chart := (R.restriction c).chart
def pair : E.S→D.Pair := Subtype.val
def dest (q:E.S) : Fin a := if R.α c (D.l q.val)<R.α c (D.u q.val) then E.color (D.l q.val) else E.color (D.u q.val)
def B (q:E.S) := min (R.β c (D.l q.val)) (R.β c (D.u q.val))-min (R.α c (D.l q.val)) (R.α c (D.u q.val))
def sigma (q:E.S) : ℂ := specialPairSign2039 (R.α c (D.l q.val)) (R.α c (D.u q.val))
  (R.β c (D.l q.val)) (R.β c (D.u q.val))

/-- Actual retained local baseline square minor, including its true
receiver tag and absence of EVERY designated deleted pair. Its
nonzero evaluation will be constructed by the retained-baseline lemma,
not postulated for an uncorrelated projection. -/
structure RetainedMinors where
  retained : E.S→(Fin b×Fin c↪ActualBaselineCols2039 a b c r D.Pair)
  tag : ∀p i,actualBaselineTag2039 D.owner D.next D.l (retained p i)=D.next (D.owner (D.l p.val))
  excludes : ∀p q,Sum.inr q.val∉Set.range (retained p)
  witness : ∀p,∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
    (deletedMinor2039 (trueReceiverRows2039 (actualBaseline2039 D.owner D.next D.l D.u Y Z)
      (D.next (D.owner (D.l p.val)))) (retained p)).det≠0

variable (W : E.RetainedMinors)

theorem retainedNotDeleted (p:E.S) (q:D.Pair) (h:Sum.inr q∈Set.range (W.retained p)) :
    E.deleted q=false := by
  cases he:E.deleted q
  · rfl
  · exact False.elim (W.excludes p ⟨q,he⟩ h)

theorem normalSlack (p:E.S) (q:D.Pair)
    (h:R.normal (D.l q)=true ∧ R.normal (D.u q)=true) :
    0+min (R.β c (D.l q)) (R.β c (D.u q)) < E.B p+min (R.α c (D.l q)) (R.α c (D.u q)) := by
  have hl := R.aboveBeta c (D.l q)
  have hu := R.aboveBeta c (D.u q)
  have el : R.α c (D.l q)=R.shift c+(D.physicalChart c).α (D.l q) := by simp [SpecialMixedRates2039.α,h.1]
  have eu : R.α c (D.u q)=R.shift c+(D.physicalChart c).α (D.u q) := by simp [SpecialMixedRates2039.α,h.2]
  rw [el,eu]
  omega

/-- Construct true correction chart fields from literal ordered-rate
identities and retained actual minors. This adds no independent B/W;
`SpecialCorrectionChart2039` computes those from adjugates. -/
def correctionChart : SpecialCorrectionChart2039 E.chart E.S := by
  classical
  refine {
    pair := E.pair
    pairInj := Subtype.val_injective
    retained := W.retained
    retainedTag := W.tag
    outside := W.excludes
    A := fun _=>0
    B := E.B
    dest := E.dest
    sigma := E.sigma
    sigmaNZ := fun p=>specialPairSignNZ2039 _ _ _ _
    sameOrder := ?_
    crossOrder := ?_
    ownLead := ?_
    retainedLeadZero := ?_
    retainedWitness := W.witness
  }
  · intro q p h _ hg
    change (R.α c (D.l q)=R.α c (D.u q) ∧ R.vel c (D.l q)=R.vel c (D.u q)) ∨
      0+min (R.β c (D.l q)) (R.β c (D.u q))≤E.B p+min (R.α c (D.l q)) (R.α c (D.u q))
    rcases h with h|h
    · change q=p.val at h
      subst q
      right
      have hr := E.deletedRate p.val p.2
      unfold B
      omega
    · rcases E.keptGroup q (E.retainedNotDeleted W p q h) hg with eq|hn
      · exact Or.inl eq
      · exact Or.inr (Nat.le_of_lt (E.normalSlack p q hn))
  · intro q p _ _
    have hG := (R.restriction c).hG
    change 0<E.B p+(R.restriction c).G+min (R.α c (D.l q)) (R.α c (D.u q))
    omega
  · intro i p
    exact orderedSpecialOwnLead2039 D.owner D.next D.l D.u R.group (R.α c) (R.β c) (R.vel c) E.pair p
      (E.color (D.l p.val)) (E.color (D.u p.val)) (E.deletedNe _ p.2) (E.deletedGroup _ p.2)
      (E.deletedAlpha _ p.2) (R.slopeDistinct c _ (E.deletedNe _ p.2) (E.deletedGroup _ p.2))
      (E.deletedRate _ p.2) (E.deletedAway _ p.2).1 (E.deletedAway _ p.2).2
      (E.deletedVel _ p.2).1 (E.deletedVel _ p.2).2 i
  · intro i q p _ h
    change packetLeadRow2039 D.owner D.next D.l D.u R.group (R.α c) (R.β c)
      (fun _=>0) E.B (R.vel c) i q p=0
    by_cases hg:R.group (D.l q)=R.group (D.u q)
    · rcases E.keptGroup _ (E.retainedNotDeleted W p q h) hg with eq|hn
      · exact equalVelocityLeadZero2039 D.owner D.next D.l D.u R.group (R.α c) (R.β c)
          (fun _=>0) E.B (R.vel c) q p eq.1 eq.2 i
      · exact strictSlackLeadZero2039 D.owner D.next D.l D.u R.group (R.α c) (R.β c)
          (fun _=>0) E.B (R.vel c) q p (E.normalSlack p q hn) i
    · unfold packetLeadRow2039
      split
      · rfl
      · rw [if_neg hg]

#print axioms retainedNotDeleted
#print axioms normalSlack
#print axioms correctionChart
end OrderedSpecialData2039
end
end RectangularH3.FA2039S
