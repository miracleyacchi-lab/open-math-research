import FAV24SymbolicChart2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

/-- A finite arbitrary indicator word, encoded in the same actual
Nat.testBit convention used by the original binary packet system. -/
def colorIndicatorBits2039 (v : ℕ→Bool) : ℕ→ℕ
| 0 => 0
| n+1 => colorIndicatorBits2039 v n ^^^ (if v n then 2^n else 0)

theorem colorIndicatorBits_read2039 (v : ℕ→Bool) (n j : ℕ) :
    (colorIndicatorBits2039 v n).testBit j=if j<n then v j else false := by
  induction n with
  | zero => simp [colorIndicatorBits2039]
  | succ n ih =>
    rw [colorIndicatorBits2039,Nat.testBit_xor,ih]
    by_cases h:j=n
    · subst j
      cases hv:v n <;> simp [hv,Nat.testBit_two_pow]
    · have lt : j<n+1 ↔ j<n := by omega
      cases hv:v n <;> simp [hv,Nat.testBit_two_pow,h,Ne.symm h,lt]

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
  have hw := p.2.isLt
  split
  · have h := min_le_left p.2.val (D.localPos p.1).val
    omega
  · have h := min_le_right p.2.val ((D.localPos p.1).val-D.localK p.1)
    omega

theorem probeDest_iff (x : Fin a) (p : D.Transfer) :
    (R.probe x).dest p=x ↔ R.dest p=x :=
  R.probe_select_iff x (D.owner p.1) (D.groupPos p.1).1
    (D.destBit p) (R.destBit_bound p)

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
  · rw [if_pos hmain,if_pos hmain]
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
  · rw [if_neg hmain,if_neg hmain]
    have hu := (D.localPos u).isLt
    have hm : D.d i+(j-D.localK u)<D.d i+(D.partitions i).q g := by
      change j<D.localK u+D.localQ u at hu
      change D.d i+(j-D.localK u)<D.d i+D.localQ u
      omega
    have he:=R.probe_select_iff x i g _ hm
    by_cases h:R.color i g (D.d i+(j-D.localK u))=x
    · rw [if_pos (he.mpr h).symm,if_pos h.symm]
    · rw [if_neg (fun z=>h (he.mp z.symm)),if_neg (fun z=>h z.symm)]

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
  have old := (R.probe x).physicalLead_eq N P hN hP p q hs x
  change packetLeadRow2039 D.owner D.next D.l D.u D.group (D.alpha N) (D.beta N P)
    (D.scaleA N) (D.scaleB N P) (R.probe x).vel x q p =
      (if x=(R.probe x).dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0) at old
  unfold packetLeadRow2039 at old ⊢
  rw [R.probeVel,R.probeVel] at old
  by_cases h:R.dest p=x
  · rw [if_pos h.symm]
    rw [if_pos ((R.probeDest_iff x p).mpr h).symm] at old
    exact old
  · rw [if_neg (fun z=>h z.symm)]
    rw [if_neg (fun z=>h ((R.probeDest_iff x p).mp z.symm))] at old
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

/-- Tags and actual coefficient columns of the single colored chart
coincide at receiver x with those of its binary probe. Every original
column is retained by the masked block definition, so no independent
column labels or row spaces are introduced. -/
theorem receiverBlock_probe (c : ℕ) (x : Fin a)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) :
    receiverBlock2039 ((R.chart c).mat Y Z) (R.chart c).tags x =
      receiverBlock2039 (((R.probe x).physicalChart c).mat Y Z) ((R.probe x).physicalChart c).tags x := by
  classical
  ext row col
  have tag : (R.chart c).tags col=x ↔ ((R.probe x).physicalChart c).tags col=x := by
    rcases col with col|p
    · rcases col with col|q
      · rcases col with ⟨u,arm⟩
        rcases arm with arm|arm <;> rfl
      · rfl
    · exact (R.probeDest_iff x p).symm
  unfold receiverBlock2039
  by_cases h:(R.chart c).tags col=x
  · rw [if_pos h,if_pos (tag.mp h)]
    rcases col with col|p
    · rcases col with col|q <;> rfl
    · change (∑q,(R.chart c).lead x q p*Y (D.l q) row.1*Z (D.u q) row.2*
          cofactorW2039 Y D.source D.basis D.src D.q0 D.qs q p)=
        ∑q,((R.probe x).physicalChart c).lead x q p*Y (D.l q) row.1*Z (D.u q) row.2*
          cofactorW2039 Y D.source D.basis D.src D.q0 D.qs q p
      apply Finset.sum_congr rfl
      intro q _
      by_cases hs:cofactorIndexSupport2039 D.src D.q0 D.qs q p
      · have hC := R.chart_lead c p q hs x
        have hP := (R.probe x).physicalChart_lead c p q hs x
        change ((R.probe x).physicalChart c).lead x q p =
          (if x=(R.probe x).dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0) at hP
        rw [hC,hP]
        have hd : x=R.dest p ↔ x=(R.probe x).dest p :=
          ⟨fun h=>((R.probeDest_iff x p).mpr h.symm).symm,
            fun h=>((R.probeDest_iff x p).mp h.symm).symm⟩
        by_cases he:x=R.dest p
        · rw [if_pos he,if_pos (hd.mp he)]
        · rw [if_neg he,if_neg (fun h=>he (hd.mpr h))]
      · have hz : cofactorW2039 Y D.source D.basis D.src D.q0 D.qs q p=0 := by
          by_contra h
          exact hs (cofactor_actual_support2039 Y D.source D.basis D.src D.q0 D.qs q p h)
        rw [hz]
        simp
  · rw [if_neg h,if_neg (fun h'=>h (tag.mpr h'))]

/-- One common colored grid, using the exact binary receiver proof
specialized to each actual probe; no independent full-tensor chart per
recipient is used. The receiver-fill hypotheses are discharged by the
same actual ordinary seat proof in the later raw plan connector. -/
theorem grid_of_probe_fills (c : ℕ)
    (fills : ∀x,∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
      Function.Surjective (receiverBlock2039 (((R.probe x).physicalChart c).mat Y Z)
        ((R.probe x).physicalChart c).tags x).mulVec) : GridSpan a b c r := by
  apply (R.chart c).grid_of_receiver_fills
  intro x
  obtain ⟨Y,Z,h⟩ := fills x
  refine ⟨Y,Z,?_⟩
  rw [R.receiverBlock_probe c x Y Z]
  exact h

end
end ColoredRouting2039
#print axioms colorIndicatorBits_read2039
#print axioms ColoredRouting2039.probeDest_iff
#print axioms ColoredRouting2039.probeVel
#print axioms ColoredRouting2039.physicalLead_eq
#print axioms ColoredRouting2039.receiverBlock_probe
#print axioms ColoredRouting2039.grid_of_probe_fills
end RectangularH3.FA2039S
