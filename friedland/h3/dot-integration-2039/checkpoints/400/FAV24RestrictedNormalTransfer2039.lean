import FAV24RestrictShiftNormalChartV22039
import FAV24GeneralTransferPlan2039

namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H P' H' : Type*}
  [Fintype Q] [Fintype P] [Fintype P'] [DecidableEq Q] [DecidableEq H] [DecidableEq H']

/-- Changing unrelated dummy special labels and shifting the true normal
rate chart leaves the literal original normal transfer recipe exactly as
before. The proof uses the actual supported coefficient identity;
there is no separate choice of the physical Y/Z chart or cofactor. -/
def TransferRecipePlan2039.restrictChart
    {C : PhysicalChart2039 a b c r Q P H}
    (D : NormalChartRestriction2039 (P':=P') (H':=H') C)
    {g : Fin a} {ev : Fin r} {n s d : ℕ}
    {mark : Fin n→Fin r} {markNext : Fin s→Fin r} {R : SlotRecipe2039 n (b-s) d}
    (old : TransferRecipePlan2039 C g ev mark markNext R)
    (j:P') (hj:D.select j=old.p) :
    TransferRecipePlan2039 D.chart g ev mark markNext R := by
  refine {
    p := j
    destEq := ?_
    evalEq := ?_
    localQ := old.localQ
    localPhysical := old.localPhysical
    e := old.e
    sel := old.sel
    kind := old.kind
    mask := old.mask
    sign := old.sign
    nz := old.nz
    recipeEq := old.recipeEq
    selectEq := ?_
    supportEq := ?_
    disj := ?_
    basisIndex := old.basisIndex
    basisEq := ?_
    nextComplement := ?_
    leadEq := ?_
  }
  · change C.dest (D.select j)=g
    rw [hj]
    exact old.destEq
  · change C.evalMark (D.select j)=ev
    rw [hj]
    exact old.evalEq
  · change old.localQ (old.e (.inr old.sel))=C.q0 (D.select j)
    rw [hj]
    exact old.selectEq
  · intro q h
    change cofactorIndexSupport2039 C.src C.q0 C.qs q (D.select j) at h
    rw [hj] at h
    exact old.supportEq q h
  · intro i h k
    change C.src (D.select j) i=true at h
    change old.localQ (old.e (.inr k))≠C.qs (D.select j) i
    rw [hj] at h ⊢
    exact old.disj i h k
  · intro i
    change C.basis (D.select j) i=_
    rw [hj]
    exact old.basisEq i
  · intro i h
    change C.src (D.select j) i=false at h
    change ∃k,C.basis (D.select j) i=markNext k
    rw [hj] at h ⊢
    exact old.nextComplement i h
  · intro x q h
    change cofactorIndexSupport2039 C.src C.q0 C.qs q (D.select j) at h
    change packetLeadRow2039 C.owner C.next C.l C.u D.group D.α D.β D.newA D.newB D.v x q j=_
    rw [D.lead_eq x q j h,hj]
    rw [hj] at h
    exact old.leadEq x q h

#print axioms TransferRecipePlan2039.restrictChart
end
end RectangularH3.FA2039S
