import FBCertPair04EntryDirect
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem JVactual (i : Fin 5) (j : Fin 1) : (JV j i : K)=JJ.mulVec (v i) j := by
  exact projected_nat_value VNat (J j) (JV j) (fun i => (PVprod j i).symm) i
theorem FWactual (i : Fin 5) (j : Fin 5) : (FW j i : K)=FF.mulVec (w i) j := by
  exact projected_nat_value WNat (F j) (FW j) (fun i => (PWprod j i).symm) i
theorem entries (i j : Fin 5) : natZMatrix 1009 IMA i j = JJ.mulVec (v i) (flatEquiv.symm j).1 * FF.mulVec (w i) (flatEquiv.symm j).2 := by
  change (IMA i j : K) = JJ.mulVec (v i) (idxD j) * FF.mulVec (w i) (idxG j)
  rw [←JVactual, ←FWactual]
  have h := congrArg (fun t : Nat => (t : K)) (entryNatDirect i j)
  simpa using h
theorem LocalOnto (R : Matrix (Fin 1) (Fin 5) K) : ∃ l : Fin 5→K, (∑ i,l i • (JJ*Corr i*FF.transpose))=R :=
  selected_outer_onto JJ FF v w flatEquiv _ _ entries IMinverse R
theorem Augmented (R : Matrix (Fin 20) (Fin 25) K) : ∃ Xfree : Matrix (Fin 19) (Fin 25) K, ∃ Yrad : Matrix (Fin 20) (Fin 20) K, ∃ l : Fin 5→K, A0*Xfree+Yrad*BT.transpose+(∑ i,l i • Corr i)=R := by
  have hF : ∀ x : Fin 25→K, FF.mulVec x=0 → ∃ v,BT.transpose.transpose.mulVec v=x := by
    simpa only [Matrix.transpose_transpose] using kernelB
  exact augmented_surjective A0 BT.transpose JJ FF Corr kernelA hF ontoF LocalOnto R
-- Literal integer augmentation, same physical products and selected rows.
def Aint : Matrix (Fin 20) (Fin 19) Int := fun l u => ANat l u
def Bint : Matrix (Fin 20) (Fin 25) Int := fun l u => BNat u l
def Cint (i : Fin 5) : Matrix (Fin 20) (Fin 25) Int := outer (fun l => (VNat l i : Int)) (fun j => (WNat j i : Int))
def Sint : Matrix (Fin 20) (Fin 25) Int := fun i j => SNat j i
theorem senderRadialComplex : Function.Surjective (Sint.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod (p:=1009)
  have eq : Sint.map (Int.castRingHom K) = (natRectMatrix 1009 SNat).transpose := by
    ext i j
    simp [Sint,natRectMatrix]
  rw [eq]
  exact senderRadialMod
theorem receiverRadialComplex : Function.Surjective (Bint.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod (p:=1009)
  have eq : Bint.map (Int.castRingHom K) = BT.transpose := by
    ext i j
    simp [Bint,BT,natRectMatrix]
  rw [eq]
  exact receiverRadialMod
theorem Amod : Aint.map (Int.castRingHom K)=A0 := by
  ext i j
  simp [Aint,A0,natRectMatrix]
theorem Bmod : Bint.map (Int.castRingHom K)=BT.transpose := by
  ext i j
  simp [Bint,BT,natRectMatrix]
theorem Cmod (i : Fin 5) : (Cint i).map (Int.castRingHom K)=Corr i := by
  ext l j
  simp [Cint,Corr,outer,v,w]
theorem ComplexAugmented (R : Matrix (Fin 20) (Fin 25) ℂ) : ∃ Xfree : Matrix (Fin 19) (Fin 25) ℂ, ∃ Yrad : Matrix (Fin 20) (Fin 20) ℂ, ∃ l : Fin 5→ℂ, Aint.map (Int.castRingHom ℂ)*Xfree+Yrad*Bint.map (Int.castRingHom ℂ)+(∑ i,l i • (Cint i).map (Int.castRingHom ℂ))=R := by
  apply augmentFormula_lift_int (p:=1009) Aint Bint Cint _ R
  intro M
  simp only [Amod,Bmod,Cmod]
  exact Augmented M
#print axioms actual_ownership
#print axioms senderRadialComplex
#print axioms receiverRadialComplex
#print axioms ComplexAugmented
end RectangularH3.FBOriginalV24.FBCertPair04
