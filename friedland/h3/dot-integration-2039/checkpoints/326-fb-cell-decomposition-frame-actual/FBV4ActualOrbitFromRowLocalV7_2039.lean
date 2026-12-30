import FBV4PairActualSliceV7_2039
import FBV4TrueRadialSampleV9_2039
import FBActualAmbientOrbitFinalV4_2039

/- Exact conditional original all-q producer. Every actual local witness
   is inserted into the same polynomial family, all 179 row slices made
   onto at some samples, then the accepted common-open lemma makes one
   actual evaluation work. The separate genuine radial coordinate seed
   guarantees full physical radial rank at that SAME evaluation. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial RectangularH3.PaperPencil
open scoped BigOperators
noncomputable section

def v4AmbientEquiv (c:Fin 3):V4A c×V4B c≃V4Rad c⊕Fin (v4a c*v4b c-v4r c):=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    fin_cases c <;> decide +kernel)

theorem v4_actual_orbit_from_row_local_witnesses (c:Fin 3)
    (localWitness:∀i j:V4BlockIndex c,V4LocalWitness (V4PairId c i j)):
    ∃ mark:Fin 6↪Fin (v4r c),
      QRActualOrbitRecords2039 (a:=v4a c) (b:=v4b c) (R:=V4R c) (B:=V4U c) mark :=by
  classical
  have slices:=v4_pair_slices_from_row_local c localWitness
  have rad:=v4_true_radial_sample_onto c
  obtain ⟨u,hfull,hr⟩:=v4CommonPhysical_from_pair_slices c slices rad
  let X:V4Ordinary c→V4A c→ℂ:=fun o a=>eval u (v4X c o a)
  let Y:V4Ordinary c→V4B c→ℂ:=fun o b=>eval u (v4Y c o b)
  have rx (l:V4Rad c) (a:V4A c):
      eval u (v4Xr c l a)=fbRadialX (v4axisA c) (v4labelEquiv c) X l a:=by
    rcases h:(v4labelEquiv c).symm l with i|o <;> simp [v4Xr,h,fbRadialX,X]
  have ry (l:V4Rad c) (b:V4B c):
      eval u (v4Yr c l b)=fbRadialY (v4axisB c) (v4labelEquiv c) Y l b:=by
    rcases h:(v4labelEquiv c).symm l with i|o <;> simp [v4Yr,h,fbRadialY,Y]
  have eqR:(v4TrueRadialMatrix c).map (MvPolynomial.eval u)=
      ambientRadial (fbRadialX (v4axisA c) (v4labelEquiv c) X) (fbRadialY (v4axisB c) (v4labelEquiv c) Y):=by
    ext l t
    simp [v4TrueRadialMatrix,ambientRadial,rx,ry]
  rw [eqR] at hr
  have eqM:(v4PhysicalMatrix c).map (MvPolynomial.eval u)=
      ambientPhysicalMatrix X Y
        (fbRadialX (v4axisA c) (v4labelEquiv c) X) (fbRadialY (v4axisB c) (v4labelEquiv c) Y)
        (physicalFreeCell (v4axisA c) (v4axisB c)) (physicalPrivateCell (v4axisA c) (v4axisB c))
        (physicalOwnerA (v4axisA c)) (physicalOwnerB (v4axisB c)):=by
    rw [v4PhysicalMatrix,ambientPhysicalMatrix_map]
    simp only [rx,ry]
    rfl
  rw [eqM] at hfull
  exact ⟨fbTagMark (v4labelEquiv c),
    fbActualOrbit_of_full_ambient2039 (v4axisA c) (v4axisB c) (v4labelEquiv c)
      (v4AmbientEquiv c) X Y hr hfull⟩

/-- Exact original broad polynomial offer at the three literal rows.
    Uses the already accepted numerical-core-to-poly theorem. -/
theorem v4_poly_orbit_from_row_local_witnesses (c:Fin 3)
    (localWitness:∀i j:V4BlockIndex c,V4LocalWitness (V4PairId c i j)):
    ∃mark:Fin 6↪Fin (v4r c),
      QROriginalOrbitSeed2039 (a:=v4a c) (b:=v4b c) (c:=v4c c) (R:=V4R c) (B:=V4U c) mark :=by
  obtain ⟨mark,orb⟩:=v4_actual_orbit_from_row_local_witnesses c localWitness
  exact ⟨mark,qrNumericalOrbit_to_poly2039 mark orb⟩

#print axioms v4_actual_orbit_from_row_local_witnesses
#print axioms v4_poly_orbit_from_row_local_witnesses
end
end RectangularH3.FBOriginalV24
