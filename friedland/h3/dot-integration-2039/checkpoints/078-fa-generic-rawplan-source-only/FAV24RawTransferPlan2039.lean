import FAV24RawChart2039
import FAV24GeneralTransferPlan2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

namespace RawChart2039
noncomputable section
variable {a b r np ng : ℕ} (D : RawChart2039 a b r np ng)

/-- The per-transfer data check is entirely the real finite label map,
its basis complement, the same source label, its actual mask, and
cofactor support. The generic raw chart already proves the literal
complex leading coefficient. No new Y,Z or rank is supplied here. -/
def transfer_of_arithmetic (c : ℕ) (h : D.OK)
    (p : Fin np) (g : Fin a) (ev : Fin r)
    {n s d : ℕ} (mark : Fin n→Fin r) (markNext : Fin s→Fin r)
    (R : SlotRecipe2039 n (b-s) d)
    (destEq : D.dest p=g) (evalEq : D.ev p=ev)
    (localQ : Fin n↪D.Pair) (localPhysical : ∀i,D.l (localQ i)=mark i)
    (e : Fin (b-s)⊕Fin d≃Fin n) (sel : Fin d) (kind : Bool) (mask : Fin n→Bool)
    (recipeEq : R=transferRecipe2039 e sel kind mask)
    (selectEq : localQ (e (.inr sel))=D.q0 h p)
    (supportEq : ∀q,cofactorIndexSupport2039 D.src (D.q0 h) (D.qs h) q p→q∈Set.range localQ)
    (disj : ∀i,D.src p i=true→∀j,localQ (e (.inr j))≠D.qs h p i)
    (basisIndex : Fin b≃Fin (b-s)⊕Fin s)
    (basisEq : ∀i,D.basis p i=Sum.elim (fun j=>mark (e (.inl j))) markNext (basisIndex i))
    (nextComplement : ∀i,D.src p i=false→∃j,D.basis p i=markNext j)
    (maskEq : ∀i,D.mask p (mark i)=(if kind then mask i else decide (i=e (.inr sel)))) :
    TransferRecipePlan2039 (D.physical c h) g ev mark markNext R := by
  classical
  refine {
    p := p
    destEq := destEq
    evalEq := evalEq
    localQ := localQ
    localPhysical := localPhysical
    e := e
    sel := sel
    kind := kind
    mask := mask
    sign := (D.sign p : ℂ)
    nz := by exact_mod_cast h.signNZ p
    recipeEq := recipeEq
    selectEq := selectEq
    supportEq := supportEq
    disj := disj
    basisIndex := basisIndex
    basisEq := basisEq
    nextComplement := nextComplement
    leadEq := ?_
  }
  intro i q hs
  change packetLeadRow2039 D.owner D.next D.l D.u D.group D.alpha D.beta D.A D.B D.v i q p=_
  rw [D.lead_eq_expected h p q hs i,destEq]
  obtain ⟨j,rfl⟩ := supportEq q hs
  unfold physicalLeadSelect2039
  rw [localQ.injective.extend_apply]
  rw [localPhysical j]
  unfold expectedVal
  rw [maskEq]
  by_cases hi:i=g <;> simp [hi]

end
end RawChart2039
#print axioms RawChart2039.transfer_of_arithmetic
end RectangularH3.FA2039S
