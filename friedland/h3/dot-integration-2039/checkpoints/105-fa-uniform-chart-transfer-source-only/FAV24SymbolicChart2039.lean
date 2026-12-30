import FAV24SymbolicGlobalCoefficient2039

namespace RectangularH3.FA2039S
open RectangularH3

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

/-- The complete genuine V24 common physical chart exists for EVERY
actual variable-length owner-group partition and its finite destination
bit masks. No point-specific order, sign or arbitrary cofactor/rank
certificate is supplied. Uniform scales and true coordinate complements
are constructed from the original finite data. -/
def physicalChart (c : ℕ) : PhysicalChart2039 a b c r D.Pair D.Transfer D.Group := by
  classical
  let N := Classical.choose D.commonRates
  let P := Classical.choose (Classical.choose_spec D.commonRates)
  have h := Classical.choose_spec (Classical.choose_spec D.commonRates)
  let centers := Classical.choose (choosePacketCenters2039 D.Group)
  have hc : Function.Injective centers := Classical.choose_spec (choosePacketCenters2039 D.Group)
  let G := Classical.choose (chooseCommonScale2039 (D.scaleA N))
  have hG := Classical.choose_spec (chooseCommonScale2039 (D.scaleA N))
  refine {
    owner := D.owner
    next := D.next
    noFix := D.noFix
    l := D.l
    u := D.u
    same := fun q=>q.2
    source := D.source
    evalMark := D.evalMark
    basis := D.basis
    src := D.src
    q0 := D.q0
    qs := D.qs
    dest := D.dest
    hl0 := D.l_q0
    hls := D.l_qs
    hu0 := D.u_q0
    hus := D.u_qs
    nextOwner := D.complementNext
    G := G
    hG := hG.1
    group := D.group
    center := centers
    centerInj := hc
    α := D.alpha N
    β := D.beta N P
    A := D.scaleA N
    B := D.scaleB N P
    v := D.vel
    slopeDistinct := fun q ne same=>D.slopeDistinct N P h.1 h.2.1 _ _ ne same
    sameOrder := ?_
    crossOrder := ?_
    isolation := ?_
  }
  · intro q p hs ne same
    have he := D.supportEval p q hs
    rw [he] at ne same ⊢
    exact (D.sameGroupNorm N P h.2.2.1 h.2.2.2 p q hs same ne (D.dest p)).1
  · intro q p hs _
    have hlt : D.scaleA N p<G := hG.2 p
    omega
  · intro i q p hi hs
    rw [D.physicalLead_eq N P h.2.2.1 h.2.2.2 p q hs i,if_neg hi]

/-- This exact chart's literal leading coefficient identity is still
available to every physical transfer recipe. -/
theorem physicalChart_lead (c : ℕ) (p : D.Transfer) (q : D.Pair)
    (hs : cofactorIndexSupport2039 D.src D.q0 D.qs q p) (i : Fin a) :
    (D.physicalChart c).lead i q p =
      if i=D.dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0 := by
  let N := Classical.choose D.commonRates
  let P := Classical.choose (Classical.choose_spec D.commonRates)
  have h := Classical.choose_spec (Classical.choose_spec D.commonRates)
  change packetLeadRow2039 D.owner D.next D.l D.u D.group (D.alpha N) (D.beta N P)
    (D.scaleA N) (D.scaleB N P) D.vel i q p=_
  exact D.physicalLead_eq N P h.2.2.1 h.2.2.2 p q hs i

end
end OwnerSystem2039
#print axioms OwnerSystem2039.physicalChart
#print axioms OwnerSystem2039.physicalChart_lead
end RectangularH3.FA2039S
