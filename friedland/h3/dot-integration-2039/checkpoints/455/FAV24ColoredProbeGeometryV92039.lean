import FAV24SymbolicChart2039
import FAV24ColorBitsV32039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix
open scoped BigOperators

/-- Additional routing on the SAME physical OwnerSystem: no new labels,
partitions, sources, selected complements, cofactor columns or ranks.
An alternative axis for a binary probe is only literal finite incidence. -/
structure ColoredRouting2039 {a b r : ℕ} (D : OwnerSystem2039 a b r) where
  color : ∀i:Fin a,Fin (D.ng i)→ℕ→Fin a
  away : ∀i g j,color i g j≠i ∧ color i g j≠D.next i
  alternate : Fin a→Fin a→Fin a
  alternateAway : ∀x i,alternate x i≠i ∧ alternate x i≠D.next i ∧ alternate x i≠x

namespace ColoredRouting2039
variable {a b r : ℕ} {D : OwnerSystem2039 a b r} (R : ColoredRouting2039 D)

/-- Recipient-specific binary probe. It uses the original actual
owner/pair/group/position data; only colors are changed. In particular
probe equality must never be used to replace the one common chart. -/
def probe (x : Fin a) : OwnerSystem2039 a b r where
  M:=D.M
  d:=D.d
  ng:=D.ng
  next:=D.next
  noFix:=D.noFix
  labels:=D.labels
  partitions:=D.partitions
  sizeEq:=D.sizeEq
  nextBound:=D.nextBound
  sendA:=fun i _=>R.alternate x i
  sendB:=fun i g=>if x≠i ∧ x≠D.next i then x else D.sendB i g
  awayA:=fun i _=>⟨(R.alternateAway x i).1,(R.alternateAway x i).2.1⟩
  awayB:=by
    intro i g
    split
    · assumption
    · exact D.awayB i g
  bits:=fun i g=>colorIndicatorBits2039 (fun j=>decide (R.color i g j=x))
    (D.d i+(D.partitions i).q g)

def dest (p : D.Transfer) : Fin a :=
  R.color (D.owner p.1) (D.groupPos p.1).1 (D.destBit p)

theorem destAway (p : D.Transfer) :
    R.dest p≠D.owner p.1 ∧ R.dest p≠D.next (D.owner p.1) :=
  R.away _ _ _

theorem probe_select_iff (x i : Fin a) (g : Fin (D.ng i)) (j : ℕ)
    (hj : j<D.d i+(D.partitions i).q g) :
    (if ((R.probe x).bits i g).testBit j then (R.probe x).sendB i g
      else (R.probe x).sendA i g)=x ↔ R.color i g j=x := by
  change (if (colorIndicatorBits2039 (fun j=>decide (R.color i g j=x))
      (D.d i+(D.partitions i).q g)).testBit j then
        (if x≠i ∧ x≠D.next i then x else D.sendB i g) else R.alternate x i)=x ↔ _
  rw [colorIndicatorBits_read2039,if_pos hj]
  by_cases h:R.color i g j=x
  · have ha : x≠i ∧ x≠D.next i := h ▸ R.away i g j
    simp [h,ha]
  · simp [h,(R.alternateAway x i).2.2]

theorem destBit_bound (p : D.Transfer) :
    D.destBit p<D.d (D.owner p.1)+D.localQ p.1 := by
  unfold OwnerSystem2039.destBit
  have hu := (D.localPos p.1).isLt
  change (D.localPos p.1).val<D.localK p.1+D.localQ p.1 at hu
  have hw := p.2.isLt
  split
  · have h := min_le_left p.2.val (D.localPos p.1).val
    omega
  · have h := min_le_right p.2.val ((D.localPos p.1).val-D.localK p.1)
    omega

theorem probeDest_iff (x : Fin a) (p : D.Transfer) :
    (R.probe x).dest p=x ↔ R.dest p=x :=
  R.probe_select_iff x (D.owner p.1) (D.groupPos p.1).1
    (D.destBit p) (destBit_bound (D:=D) p)

noncomputable section

/-- In a filler main coordinate j≥d, the genuine velocity can be chosen
zero. No retained original packet coefficient uses its velocity as
the surviving main min-index. For all other positions take the actual
one-hot color. The binary probe at x matches THIS full velocity row:
filler direction goes to its alternate axis, which is never x. -/
def vel (u : Fin r) (x : Fin a) : ℂ :=
  if (D.localPos u).val<D.localK u then
    if (D.localPos u).val<D.d (D.owner u) then
      if x=R.color (D.owner u) (D.groupPos u).1 (D.localPos u).val then 1 else 0
    else 0
  else if x=R.color (D.owner u) (D.groupPos u).1
    (D.d (D.owner u)+((D.localPos u).val-D.localK u)) then 1 else 0

theorem probeVel (x : Fin a) (u : Fin r) :
    (R.probe x).vel u x=R.vel u x := by
  unfold OwnerSystem2039.vel
  let i:=D.owner u
  let g:=(D.groupPos u).1
  let j:=(D.localPos u).val
  change (if x=(R.probe x).direction u then (1:ℂ) else 0)=_
  unfold vel OwnerSystem2039.direction
  change (if x=(if (if j<D.localK u then
      decide (j<D.d i) && ((R.probe x).bits i g).testBit j
      else ((R.probe x).bits i g).testBit (D.d i+(j-D.localK u)))
        then (R.probe x).sendB i g else (R.probe x).sendA i g)
      then (1:ℂ) else 0)=
    if j<D.localK u then
      if j<D.d i then if x=R.color i g j then 1 else 0 else 0
    else if x=R.color i g (D.d i+(j-D.localK u)) then 1 else 0
  by_cases hmain:j<D.localK u
  · simp only [if_pos hmain]
    by_cases hj:j<D.d i
    · rw [decide_eq_true hj,Bool.true_and,if_pos hj]
      have hm : j<D.d i+(D.partitions i).q g := by omega
      have he := R.probe_select_iff x i g j hm
      by_cases h:R.color i g j=x
      · rw [if_pos (he.mpr h).symm,if_pos h.symm]
      · rw [if_neg (fun z=>h (he.mp z.symm)),if_neg (fun z=>h z.symm)]
    · rw [decide_eq_false hj,Bool.false_and,if_neg hj]
      change (if x=R.alternate x i then (1:ℂ) else 0)=0
      rw [if_neg (R.alternateAway x i).2.2.symm]
  · simp only [if_neg hmain]
    have hu := (D.localPos u).isLt
    have hm : D.d i+(j-D.localK u)<D.d i+(D.partitions i).q g := by
      change j<D.localK u+D.localQ u at hu
      change D.d i+(j-D.localK u)<D.d i+D.localQ u
      omega
    have he:=R.probe_select_iff x i g _ hm
    by_cases h:R.color i g (D.d i+(j-D.localK u))=x
    · rw [if_pos (he.mpr h).symm,if_pos h.symm]
    · rw [if_neg (fun z=>h (he.mp z.symm)),if_neg (fun z=>h z.symm)]

/-- The probe's actual selected and complementary marks are unchanged.
Compare each component rather than asking elaboration to identify the
entire dependent support predicate in one step. -/
theorem probeBasis (x : Fin a) (p : D.Transfer) (i : Fin b) :
    (R.probe x).basis p i=D.basis p i := by
  unfold OwnerSystem2039.basis OwnerSystem2039.basisEquiv OwnerSystem2039.sourceEquiv
  simp only [probe,OwnerSystem2039.owner,OwnerSystem2039.mark,
    OwnerSystem2039.ownerPos,OwnerSystem2039.groupPos]
  unfold OwnerSystem2039.mark
  rfl

/-- The *physical* selected/complementary tag is characterized by its
actual owner, because the alternative owner is the genuine distinct
successor. This avoids comparing opaque finite-sum deciders. -/
theorem srcOwnRead (S:OwnerSystem2039 a b r) (p:S.Transfer) (i:Fin b) :
    S.src p i=true ↔ S.owner (S.basis p i)=S.owner (S.evalMark p) := by
  constructor
  · exact S.complementSame p i
  · intro h
    cases hs:S.src p i with
    | false =>
      exact False.elim (S.noFix _ ((S.complementNext p i hs).symm.trans h))
    | true => rfl

theorem probeSrc (x : Fin a) (p : D.Transfer) (i : Fin b) :
    (R.probe x).src p i=D.src p i := by
  have hB : (R.probe x).owner ((R.probe x).basis p i)=D.owner (D.basis p i) :=
    (congrArg (R.probe x).owner (R.probeBasis x p i)).trans (by rfl)
  have hE : (R.probe x).owner ((R.probe x).evalMark p)=D.owner (D.evalMark p) := by rfl
  have hmid : (R.probe x).owner ((R.probe x).basis p i)=
      (R.probe x).owner ((R.probe x).evalMark p) ↔
      D.owner (D.basis p i)=D.owner (D.evalMark p) :=
    ⟨fun h=>hB.symm.trans (h.trans hE),fun h=>hB.trans (h.trans hE.symm)⟩
  have hi : (R.probe x).src p i=true ↔ D.src p i=true :=
    (srcOwnRead (R.probe x) p i).trans (hmid.trans (srcOwnRead D p i).symm)
  cases hp:(R.probe x).src p i <;> cases hd:D.src p i <;> simp_all

theorem probeQ0 (x : Fin a) (p : D.Transfer) :
    (R.probe x).q0 p=D.q0 p := by
  apply Subtype.ext
  rfl

theorem probeQs (x : Fin a) (p : D.Transfer) (i : Fin b) :
    (R.probe x).qs p i=D.qs p i := by
  have he := R.probeSrc x p i
  apply Subtype.ext
  change ((R.probe x).qs p i).val=(D.qs p i).val
  by_cases h:D.src p i=true
  · have hp : (R.probe x).src p i=true := he.trans h
    have ep : (R.probe x).qs p i =
        (⟨((R.probe x).basis p i,(R.probe x).evalMark p),
          (R.probe x).complementSame p i hp⟩ : (R.probe x).Pair) := by
      unfold OwnerSystem2039.qs
      exact dif_pos hp
    have ed : D.qs p i =
        (⟨(D.basis p i,D.evalMark p),D.complementSame p i h⟩ : D.Pair) := by
      unfold OwnerSystem2039.qs
      exact dif_pos h
    have eu : ((R.probe x).qs p i).val=((R.probe x).basis p i,(R.probe x).evalMark p) :=
      congrArg (fun z:(R.probe x).Pair=>z.val) ep
    have ev : (D.qs p i).val=(D.basis p i,D.evalMark p) :=
      congrArg (fun z:D.Pair=>z.val) ed
    exact eu.trans ((Prod.ext (R.probeBasis x p i) rfl).trans ev.symm)
  · have hp : ¬(R.probe x).src p i=true := fun hh=>h (he.symm.trans hh)
    have ep : (R.probe x).qs p i = (R.probe x).q0 p := by
      unfold OwnerSystem2039.qs
      exact dif_neg hp
    have ed : D.qs p i = D.q0 p := by
      unfold OwnerSystem2039.qs
      exact dif_neg h
    have eu := congrArg (fun z:(R.probe x).Pair=>z.val) ep
    have ev := congrArg (fun z:D.Pair=>z.val) ed
    have eq := congrArg (fun z:D.Pair=>z.val) (R.probeQ0 x p)
    exact eu.trans (eq.trans ev.symm)

theorem probeSupport (x : Fin a) (p : D.Transfer) (q : D.Pair)
    (hs : cofactorIndexSupport2039 D.src D.q0 D.qs q p) :
    cofactorIndexSupport2039 (R.probe x).src (R.probe x).q0 (R.probe x).qs q p := by
  rcases hs with he|⟨i,hi,he⟩
  · exact Or.inl (he.trans (R.probeQ0 x p).symm)
  · exact Or.inr ⟨i,(R.probeSrc x p i).trans hi,he.trans (R.probeQs x p i).symm⟩

/-- Exact arbitrary-color leading coefficient from the accepted binary
proof at this same actual receiver. The probe equality holds on all
actual velocity entries of that receiver; all other geometry is shared. -/
theorem physicalLead_eq (N P : ℕ)
    (hN : ∀u:Fin r,D.localK u<N) (hP : ∀u:Fin r,D.localQ u<P)
    (p : D.Transfer) (q : D.Pair) (hs : cofactorIndexSupport2039 D.src D.q0 D.qs q p)
    (x : Fin a) :
    packetLeadRow2039 D.owner D.next D.l D.u D.group (D.alpha N) (D.beta N P)
      (D.scaleA N) (D.scaleB N P) R.vel x q p =
      if x=R.dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0 := by
  have hs' : cofactorIndexSupport2039 (R.probe x).src (R.probe x).q0 (R.probe x).qs q p :=
    R.probeSupport x p q hs
  have old := (R.probe x).physicalLead_eq N P hN hP p q hs' x
  change packetLeadRow2039 D.owner D.next D.l D.u D.group (D.alpha N) (D.beta N P)
    (D.scaleA N) (D.scaleB N P) (R.probe x).vel x q p =
      (if x=(R.probe x).dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0) at old
  unfold packetLeadRow2039 at old ⊢
  rw [R.probeVel,R.probeVel] at old
  by_cases h:R.dest p=x
  · rw [if_pos h.symm]
    rw [if_pos ((R.probeDest_iff x p).mpr h).symm] at old
    exact old
  · have hn : ¬ x=R.dest p := fun z=>h z.symm
    have hp : ¬ x=(R.probe x).dest p := fun z=>h ((R.probeDest_iff x p).mp z.symm)
    rw [if_neg hn]
    rw [if_neg hp] at old
    exact old

/-- One common colored physical chart; unlike the per-receiver probe,
THIS chart is fixed before all receiver choices. Its centers, rates,
sources, support and scales come unchanged from the accepted chart. -/
def chart (c : ℕ) : PhysicalChart2039 a b c r D.Pair D.Transfer D.Group := by
  let N := Classical.choose D.commonRates
  let P := Classical.choose (Classical.choose_spec D.commonRates)
  have h := Classical.choose_spec (Classical.choose_spec D.commonRates)
  refine { D.physicalChart c with
    dest := R.dest
    v := R.vel
    isolation := ?_ }
  intro x q p hx hs
  change packetLeadRow2039 D.owner D.next D.l D.u D.group (D.alpha N) (D.beta N P)
    (D.scaleA N) (D.scaleB N P) R.vel x q p=0
  rw [R.physicalLead_eq N P h.2.2.1 h.2.2.2 p q hs x,if_neg hx]

theorem chart_lead (c : ℕ) (p : D.Transfer) (q : D.Pair)
    (hs : cofactorIndexSupport2039 D.src D.q0 D.qs q p) (x : Fin a) :
    (R.chart c).lead x q p = if x=R.dest p then
      (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0 := by
  let N := Classical.choose D.commonRates
  let P := Classical.choose (Classical.choose_spec D.commonRates)
  have h := Classical.choose_spec (Classical.choose_spec D.commonRates)
  change packetLeadRow2039 D.owner D.next D.l D.u D.group (D.alpha N) (D.beta N P)
    (D.scaleA N) (D.scaleB N P) R.vel x q p=_
  exact R.physicalLead_eq N P h.2.2.1 h.2.2.2 p q hs x

end
end ColoredRouting2039
#print axioms ColoredRouting2039.probeDest_iff
#print axioms ColoredRouting2039.probeVel
#print axioms ColoredRouting2039.srcOwnRead
#print axioms ColoredRouting2039.probeSrc
#print axioms ColoredRouting2039.probeBasis
#print axioms ColoredRouting2039.probeQ0
#print axioms ColoredRouting2039.probeQs
#print axioms ColoredRouting2039.probeSupport
#print axioms ColoredRouting2039.physicalLead_eq
#print axioms ColoredRouting2039.chart_lead
end RectangularH3.FA2039S
