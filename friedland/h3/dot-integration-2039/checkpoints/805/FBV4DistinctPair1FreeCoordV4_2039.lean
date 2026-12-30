import FBV4DistinctPair1GroupCorrV4_2039

/- Exact split of the timed-out GroupLiftV3 source. Source-only until independent verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Coordinate bijection of the real 57 physical free columns. -/
theorem dp1RankIndexOnto2039 : ∀ v:DP1Free2039,∃u:DP1Nonleader2039,dp1RankIndex2039 u=v:=by
  have inj : Function.Injective dp1RankIndex2039 := fun _ _ h => dp1RankIndexUnique2039 _ _ h
  have cards : Fintype.card DP1Nonleader2039 = Fintype.card DP1Free2039 := by
    rw [dp1NonleaderCard2039]
    change 57 = Fintype.card (Fin 19 × Fin 3)
    simp [Fintype.card_prod]
  exact ((Fintype.bijective_iff_injective_and_card dp1RankIndex2039).mpr ⟨inj,cards⟩).2
noncomputable def dp1RankEquiv2039 : DP1Nonleader2039≃DP1Free2039 :=
  Equiv.ofBijective dp1RankIndex2039 ⟨dp1RankIndexUnique2039,dp1RankIndexOnto2039⟩

def dp1FullFreeActual2039 (point:DP1Var2039→ℂ) : Matrix DP1Label2039 DP1Nonleader2039 ℂ :=
  fun l u=>MvPolynomial.eval point (dp1PolyAFull2039 l (dp1RankEquiv2039 u))
def dp1TopFreeActual2039 (point:DP1Var2039→ℂ) : Matrix DP1Nonleader2039 DP1Nonleader2039 ℂ :=
  fun l u=>dp1FullFreeActual2039 point (.inl l) u

theorem dp1TopFreeActualOnto2039 (point:DP1Var2039→ℂ)
    (surj:Function.Surjective (dp1PolyAFree2039.map (MvPolynomial.eval point)).mulVec):
    Function.Surjective (dp1TopFreeActual2039 point).mulVec:=by
  intro y
  obtain ⟨x,hx⟩:=surj y
  refine ⟨fun u=>x (dp1RankEquiv2039 u),?_⟩
  funext l
  have h:=congrFun hx l
  change (∑ u:DP1Nonleader2039,MvPolynomial.eval point (dp1PolyAFree2039 l (dp1RankEquiv2039 u))*
      x (dp1RankEquiv2039 u))=y l
  rw [Equiv.sum_comp (dp1RankEquiv2039) (fun v=>MvPolynomial.eval point (dp1PolyAFree2039 l v)*x v)]
  exact h

#print axioms dp1RankIndexOnto2039
#print axioms dp1TopFreeActualOnto2039
end
end RectangularH3.FBOriginalV24
