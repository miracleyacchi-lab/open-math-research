import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Complex.Basic
import FBV4ActualFiniteLayoutV3
import FBActualBlockPolynomialFactorsV2
import FBPhysicalCellPartitionV2
import FBCoordinateReceiverQuotientV3
import FBGlobalAmbientPhysicalV5

/- One literal global V.4 polynomial configuration for each of the three
   actual formats. Six fixed genuine marked products, true column-block
   support, one ordinary variable tuple, exact physical column tag. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

local notation "MK" => Fin 6
abbrev V4A (c:Fin 3):=Fin (v4a c)
abbrev V4B (c:Fin 3):=Fin (v4b c)
abbrev V4R (c:Fin 3):=Fin (v4a c-6)
abbrev V4U (c:Fin 3):=Fin (v4b c-6)
abbrev V4Rad (c:Fin 3):=Fin (v4r c)
abbrev V4Vars (c:Fin 3):=BlockFactorVars (V4Ordinary c) (V4A c) (V4B c)
abbrev V4Pol (c:Fin 3):=MvPolynomial (V4Vars c) ℂ

/-- Actual A marked and nonmarked axes, with no artificial grouping. -/
noncomputable def v4axisA (c:Fin 3):MK⊕V4R c≃V4A c:=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    have h:6≤v4a c:=by fin_cases c <;> decide +kernel
    omega)

noncomputable def v4BEquiv (c:Fin 3):V4BCells c≃V4B c:=
  Fintype.equivOfCardEq ((v4_B_card c).trans (Fintype.card_fin _).symm)

/-- All unmarked B coordinates are literally the complement of the six
    chosen local-width-four first columns. -/
noncomputable def v4unmarkedB (c:Fin 3):V4U c≃Unselected (v4markB c):=by
  classical
  letI:Fintype (Unselected (v4markB c)):=Fintype.ofFinite _
  have h:=Fintype.card_congr (receiverCoordEquiv (v4markB c))
  rw [Fintype.card_sum,Fintype.card_fin,v4_B_card] at h
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)

noncomputable def v4axisB (c:Fin 3):MK⊕V4U c≃V4B c:=
  ((Equiv.refl MK).sumCongr (v4unmarkedB c)).trans ((receiverCoordEquiv (v4markB c)).trans (v4BEquiv c))

noncomputable def v4labelEquiv (c:Fin 3):MK⊕V4Ordinary c≃V4Rad c:=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin];rw [Nat.add_comm,v4_ord_card])

def v4blockO (c:Fin 3):V4Ordinary c→V4BlockIndex c:=Sigma.fst
noncomputable def v4blockB (c:Fin 3) (b:V4B c):V4BlockIndex c:=(v4BEquiv c).symm b |>.1
noncomputable def v4blockRad (c:Fin 3) (l:V4Rad c):V4BlockIndex c:=
  Sum.elim (v4markBlock c) (v4blockO c) ((v4labelEquiv c).symm l)

theorem v4axisB_mark_block (c:Fin 3) (i:MK):v4blockB c (v4axisB c (.inl i))=v4markBlock c i := by
  change ((v4BEquiv c).symm ((v4BEquiv c) ((receiverCoordEquiv (v4markB c)) (.inl i)))).1=v4markBlock c i
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def v4X (c:Fin 3):V4Ordinary c→V4A c→V4Pol c:=blockXPoly (K:=ℂ) (B:=V4B c)
noncomputable def v4Y (c:Fin 3):V4Ordinary c→V4B c→V4Pol c:=blockYPoly (K:=ℂ) (A:=V4A c) (v4blockO c) (v4blockB c)
noncomputable def v4Xr (c:Fin 3) (l:V4Rad c) (a:V4A c):V4Pol c:=
  match (v4labelEquiv c).symm l with
  | .inl i=>MvPolynomial.C (if a=v4axisA c (.inl i) then 1 else 0)
  | .inr o=>v4X c o a
noncomputable def v4Yr (c:Fin 3) (l:V4Rad c) (b:V4B c):V4Pol c:=
  match (v4labelEquiv c).symm l with
  | .inl i=>MvPolynomial.C (if b=v4axisB c (.inl i) then 1 else 0)
  | .inr o=>v4Y c o b

theorem v4Y_supported (c:Fin 3) (o:V4Ordinary c) (b:V4B c)
    (he:v4blockB c b≠v4blockO c o):v4Y c o b=0:=blockYPoly_supported (K:=ℂ) (A:=V4A c) _ _ _ _ he

theorem v4Yr_supported (c:Fin 3) (l:V4Rad c) (b:V4B c)
    (he:v4blockB c b≠v4blockRad c l):v4Yr c l b=0:=by
  classical
  rcases h:(v4labelEquiv c).symm l with i|o
  · have hne:b≠v4axisB c (.inl i):=by
      intro e
      apply he
      rw [e,v4axisB_mark_block]
      simp [v4blockRad,h]
    simp [v4Yr,h,hne]
  · have hne:v4blockB c b≠v4blockO c o:=by simpa [v4blockRad,h] using he
    simp [v4Yr,h,v4Y_supported _ _ _ hne]

/-- True global physical map and the true full radial map use these same
    polynomial factors. Definitions retain ALL original free, radial,
    ordinary/private directions, never shared-row movements. -/
noncomputable def v4PhysicalMatrix (c:Fin 3):=
  ambientPhysicalMatrix (v4X c) (v4Y c) (v4Xr c) (v4Yr c)
    (physicalFreeCell (v4axisA c) (v4axisB c))
    (physicalPrivateCell (v4axisA c) (v4axisB c))
    (fun p:PhysicalPrivate MK (V4R c) (V4U c)=>v4axisA c (.inl (physicalPrivateOwner p)))
    (fun p:PhysicalPrivate MK (V4R c) (V4U c)=>v4axisB c (.inl (physicalPrivateOwner p)))
noncomputable def v4TrueRadialMatrix (c:Fin 3):=ambientRadial (v4Xr c) (v4Yr c)

noncomputable def v4RowTag (c:Fin 3):=ambientRowTag (A:=V4A c) (v4blockO c) (v4blockB c)
noncomputable def v4ColumnTag (c:Fin 3):=
  ambientColumnTag (v4blockO c) (v4blockRad c) (v4blockB c)
    (physicalFreeCell (v4axisA c) (v4axisB c))
    (physicalPrivateCell (v4axisA c) (v4axisB c))
    (fun p:PhysicalPrivate MK (V4R c) (V4U c)=>v4axisB c (.inl (physicalPrivateOwner p)))

/-- Exact literal physical support, then use the already accepted common
    polynomial+actual-column-slice theorem.  A pair slice witness remains
    required for every actual ordered pair, with original same-block
    convention; no unverified local rank is supplied here. -/
theorem v4CommonPhysical_from_pair_slices (c:Fin 3)
    (each:∀i:V4BlockIndex c×V4BlockIndex c,∃u:V4Vars c→ℂ,
      Function.Surjective (((v4PhysicalMatrix c).submatrix (fun r:TaggedRows (v4RowTag c) i=>r.val) id).map (MvPolynomial.eval u)).mulVec)
    (rad:∃u:V4Vars c→ℂ,Function.Surjective ((v4TrueRadialMatrix c).map (MvPolynomial.eval u)).mulVec) :
    ∃u:V4Vars c→ℂ,Function.Surjective ((v4PhysicalMatrix c).map (MvPolynomial.eval u)).mulVec ∧
      Function.Surjective ((v4TrueRadialMatrix c).map (MvPolynomial.eval u)).mulVec := by
  classical
  have supp:∀r k,v4RowTag c r≠v4ColumnTag c k→v4PhysicalMatrix c r k=0 :=
    ambientPhysicalMatrix_supported _ _ _ _ _ _ _ _ _ _ _ (v4Y_supported c) (v4Yr_supported c)
  obtain ⟨u,_,h,hr⟩:=common_supported_ambient_with_radial (v4RowTag c) (v4ColumnTag c) (v4PhysicalMatrix c)
    (v4TrueRadialMatrix c) supp each rad 1 one_ne_zero
  exact ⟨u,h,hr⟩

#print axioms v4axisB_mark_block
#print axioms v4Y_supported
#print axioms v4Yr_supported
#print axioms v4CommonPhysical_from_pair_slices
end
end RectangularH3.FBOriginalV24
