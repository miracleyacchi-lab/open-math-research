import FAV24SpecialBaselinePolynomial2039
import FAV24ZeroPairLeading2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H S : Type*}
  [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]

/-- Genuine special pair correction data on ONE common normal/special
chart. No arbitrary correction matrix is supplied. Every special
correction is the polynomial adjugate vector of an actual retained local
baseline minor, with all designated deleted pairs excluded from it.
The remaining scalar leading orders and nonzero minor witnesses are
explicit obligations of the special ordered-class construction. -/
structure SpecialCorrectionChart2039 (C : PhysicalChart2039 a b c r Q P H) (S : Type*) where
  pair : S→Q
  pairInj : Function.Injective pair
  retained : S→(Fin b×Fin c↪ActualBaselineCols2039 a b c r Q)
  retainedTag : ∀p i,actualBaselineTag2039 C.owner C.next C.l (retained p i)=C.next (C.owner (C.l (pair p)))
  outside : ∀p q,Sum.inr (pair q)∉Set.range (retained p)
  A B : S→ℕ
  dest : S→Fin a
  sigma : S→ℂ
  sigmaNZ : ∀p,sigma p≠0
  sameOrder : ∀q p,q=pair p ∨ Sum.inr q∈Set.range (retained p) →
    C.l q≠C.u q→C.group (C.l q)=C.group (C.u q)→
      (C.α (C.l q)=C.α (C.u q) ∧ C.v (C.l q)=C.v (C.u q)) ∨
      A p+min (C.β (C.l q)) (C.β (C.u q))≤B p+min (C.α (C.l q)) (C.α (C.u q))
  crossOrder : ∀q p,q=pair p ∨ Sum.inr q∈Set.range (retained p) →
    C.group (C.l q)≠C.group (C.u q)→
      A p<B p+C.G+min (C.α (C.l q)) (C.α (C.u q))
  ownLead : ∀i p,packetLeadRow2039 C.owner C.next C.l C.u C.group C.α C.β A B C.v i (pair p) p=
      if i=dest p then sigma p else 0
  retainedLeadZero : ∀i q p,q≠pair p→Sum.inr q∈Set.range (retained p)→
    packetLeadRow2039 C.owner C.next C.l C.u C.group C.α C.β A B C.v i q p=0
  retainedWitness : ∀p,∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
    (deletedMinor2039 (trueReceiverRows2039 (actualBaseline2039 C.owner C.next C.l C.u Y Z)
      (C.next (C.owner (C.l (pair p))))) (retained p)).det≠0

namespace SpecialCorrectionChart2039
variable {C : PhysicalChart2039 a b c r Q P H} (D : SpecialCorrectionChart2039 C S)
def localRows (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (p : S) :=
  trueReceiverRows2039 (actualBaseline2039 C.owner C.next C.l C.u Y Z)
    (C.next (C.owner (C.l (D.pair p))))
def det (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (p : S) : ℂ :=
  (deletedMinor2039 (D.localRows Y Z p) (D.retained p)).det
def kernel (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (p : S) :=
  deletedPairKernel2039 (D.localRows Y Z p) (D.retained p) (.inr (D.pair p))
def coeff (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) : Matrix (ArmIndex a b c r) S ℂ :=
  fun j p=>D.kernel Y Z p (.inl j)
def W (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) : Matrix Q S ℂ :=
  fun j p=>D.kernel Y Z p (.inr j)

theorem W_own (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (p : S) :
    D.W Y Z (D.pair p) p=D.det Y Z p := by
  change deletedPairKernel2039 (D.localRows Y Z p) (D.retained p)
      (.inr (D.pair p)) (.inr (D.pair p))=_
  rw [deletedPairKernel_private2039 _ _ _ _ (D.outside p p),if_pos rfl]
  rfl

theorem W_potential (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (q : Q) (p : S)
    (h : D.W Y Z q p≠0) : q=D.pair p ∨ Sum.inr q∈Set.range (D.retained p) := by
  by_cases he:q=D.pair p
  · exact Or.inl he
  · right
    by_contra hout
    apply h
    change deletedPairKernel2039 (D.localRows Y Z p) (D.retained p) (.inr (D.pair p)) (.inr q)=0
    rw [deletedPairKernel_private2039 _ _ _ _ hout,if_neg (fun eq=>he (Sum.inr_injective eq))]

variable [Fintype S]

theorem cancel (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) :
    baseTangentFA2039 C.owner C.next (packetSlope2039 C.G C.group C.center C.β 0)
        (packetVel2039 C.G C.α C.v 0) Y Z * D.coeff Y Z+
      div0 C.owner C.next C.l C.u Y Z*D.W Y Z=0 := by
  rw [←Matrix.fromCols_mul_fromRows,baselineZeroChart2039]
  ext i p
  exact congrFun (deletedPair_globalCancel2039
    (actualBaseline2039 C.owner C.next C.l C.u Y Z)
    (actualBaselineTag2039 C.owner C.next C.l)
    (actualBaselineSupport2039 C.owner C.next C.l C.u Y Z)
    (C.next (C.owner (C.l (D.pair p)))) (D.retained p) (.inr (D.pair p))
    (D.retainedTag p) rfl) i

/-- The true normalized special lead has exactly ONE designated deleted
pair singleton, scaled by the nonzero full retained-minor determinant.
All other retained entries vanish by the literal scalar leading gate. -/
theorem specialLead (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) :
    packetLead2039 C.owner C.next C.l C.u C.group C.α C.β D.A D.B C.v Y Z (D.W Y Z)=
      fun i p=>specialSingletonMatrix2039 D.dest (C.l∘D.pair) (C.u∘D.pair) Y Z i p*
        (D.sigma p*D.det Y Z p) := by
  classical
  ext i p
  rcases i with ⟨i,j,k⟩
  unfold packetLead2039
  rw [Finset.sum_eq_single (D.pair p)]
  · rw [D.ownLead i p,D.W_own Y Z p]
    by_cases h:i=D.dest p <;> simp [specialSingletonMatrix2039,h,mul_assoc,mul_left_comm,mul_comm]
  · intro q _ hq
    by_cases he:Sum.inr q∈Set.range (D.retained p)
    · rw [D.retainedLeadZero i q p hq he]
      simp
    · have hz : D.W Y Z q p=0 := by
        by_contra hh
        exact (D.W_potential Y Z q p hh).elim hq he
      rw [hz,mul_zero]
  · simp

#print axioms W_own
#print axioms W_potential
#print axioms cancel
#print axioms specialLead
end SpecialCorrectionChart2039
end
end RectangularH3.FA2039S
