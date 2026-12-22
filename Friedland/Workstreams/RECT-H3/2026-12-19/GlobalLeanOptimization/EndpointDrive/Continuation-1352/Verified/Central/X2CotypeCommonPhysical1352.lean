import X2CotypeRawOpen1352
import X2CotypePairWitness1352

namespace RectangularH3.X2
open Matrix MvPolynomial Module Submodule RectangularH3.Contact
variable {K G : Type*} [Field K] [Fintype G]
variable {b : ℕ} {m : G → ℕ}

/-- One ambient frame polynomial ring carries every bank, pair and
triple guard. The witnesses used to certify the factors may be different;
all matrices are read at the same final ambient coordinate list. -/
theorem x2_cotype_common_physical1352
    (next out : G → G) (hm : ∀ g,m g ≤ b)
    (hPair : ∀ g h : G, g ≠ h → b ≤ m g + m h)
    (hn : ∀g, g ≠ next g) (ho : ∀g, g ≠ out g) (hno : ∀g, next g ≠ out g)
    (hTriple : ∀ g,m g + m (next g) + m (out g) ≤ 2*b) :
    Generic (fun x : CotypeCoord1352 G b m → K =>
      (∀ g, Function.Injective (cotypeOwnerEval1352 x g).mulVec) ∧
      (∀ g h : G, g ≠ h → LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin ⊔
        LinearMap.range (cotypeOwnerEval1352 x h).mulVecLin = ⊤) ∧
      (∀ g, Disjoint
        (LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin ⊓
          LinearMap.range (cotypeOwnerEval1352 x (next g)).mulVecLin)
        (LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin ⊓
          LinearMap.range (cotypeOwnerEval1352 x (out g)).mulVecLin))) := by
  classical
  have hOne (g : G) : Generic (fun x : CotypeCoord1352 G b m → K =>
      Function.Injective (cotypeOwnerEval1352 x g).mulVec) := by
    let A := LinearMap.toMatrix' (cotypeCoordinateFrame1352 (K:=K) (Fin.castLEEmb (hm g)))
    obtain ⟨x,hx⟩ := cotype_one_point1352 g A
    have hi : Function.Injective A.mulVec := by
      intro u v he
      unfold A at he
      simp only [LinearMap.toMatrix'_mulVec] at he
      exact cotype_coordinate_injective1352 _ he
    apply (cotype_injective_generic1352 (cotypeOwnerRaw1352 g)
      ⟨x,by rw [cotype_owner_eval1352,hx]; exact hi⟩).mono
    intro x' hx'
    rwa [cotype_owner_eval1352] at hx'
  have hTwo (g h : G) : Generic (fun x : CotypeCoord1352 G b m → K =>
      g ≠ h → LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin ⊔
        LinearMap.range (cotypeOwnerEval1352 x h).mulVecLin = ⊤) := by
    by_cases he : g = h
    · exact ⟨1,one_ne_zero,fun _ _ h' => (h' he).elim⟩
    obtain ⟨e,f,hS⟩ := cotype_pair_coordinate_witness1352 (K:=K) (hm g) (hm h) (hPair g h he)
    let A := LinearMap.toMatrix' (cotypeCoordinateFrame1352 (K:=K) e)
    let B := LinearMap.toMatrix' (cotypeCoordinateFrame1352 (K:=K) f)
    have hA : A.mulVecLin = cotypeCoordinateFrame1352 (K:=K) e :=
      Matrix.toLin'_toMatrix' _
    have hB : B.mulVecLin = cotypeCoordinateFrame1352 (K:=K) f :=
      Matrix.toLin'_toMatrix' _
    have hOnto : Function.Surjective (fromCols A B).mulVec := by
      apply (cotype_pair_test1352 A B).mpr
      rwa [hA,hB]
    obtain ⟨x,hx,hx'⟩ := cotype_pair_point1352 g h he A B
    have hG := generic_surjective (fromCols (cotypeOwnerRaw1352 g) (cotypeOwnerRaw1352 h))
      ⟨x,by rw [cotype_pair_eval1352,hx,hx']; exact hOnto⟩
    apply hG.mono
    intro y hy _
    rw [cotype_pair_eval1352] at hy
    exact (cotype_pair_test1352 _ _).mp hy
  have hThree (g : G) : Generic (fun x : CotypeCoord1352 G b m → K =>
      Function.Injective (cotypeTriple1352 (cotypeOwnerEval1352 x g)
        (cotypeOwnerEval1352 x (next g)) (cotypeOwnerEval1352 x (out g))).mulVec) := by
    obtain ⟨e,f,q,hDis⟩ := cotype_three_coordinate_witness1352 (K:=K)
      (hm g) (hm (next g)) (hm (out g)) (hTriple g)
    let A := LinearMap.toMatrix' (cotypeCoordinateFrame1352 (K:=K) e)
    let B := LinearMap.toMatrix' (cotypeCoordinateFrame1352 (K:=K) f)
    let C := LinearMap.toMatrix' (cotypeCoordinateFrame1352 (K:=K) q)
    have hA : A.mulVecLin = cotypeCoordinateFrame1352 (K:=K) e :=
      Matrix.toLin'_toMatrix' _
    have hB : B.mulVecLin = cotypeCoordinateFrame1352 (K:=K) f :=
      Matrix.toLin'_toMatrix' _
    have hC : C.mulVecLin = cotypeCoordinateFrame1352 (K:=K) q :=
      Matrix.toLin'_toMatrix' _
    have hiA : Function.Injective A.mulVec := by
      change Function.Injective A.mulVecLin
      rw [hA]
      exact cotype_coordinate_injective1352 _
    have hiB : Function.Injective B.mulVec := by
      change Function.Injective B.mulVecLin
      rw [hB]
      exact cotype_coordinate_injective1352 _
    have hiC : Function.Injective C.mulVec := by
      change Function.Injective C.mulVecLin
      rw [hC]
      exact cotype_coordinate_injective1352 _
    have hi : Function.Injective (cotypeTriple1352 A B C).mulVec := by
      apply (cotype_triple_test1352 A B C hiA hiB hiC).mpr
      rwa [hA,hB,hC]
    obtain ⟨x,hx₁,hx₂,hx₃⟩ := cotype_triple_point1352 g (next g) (out g) (hn g) (ho g) (hno g) A B C
    have hG := cotype_injective_generic1352 (cotypeTriple1352 (cotypeOwnerRaw1352 g)
      (cotypeOwnerRaw1352 (next g)) (cotypeOwnerRaw1352 (out g)))
      ⟨x,by rw [cotype_triple_eval1352,hx₁,hx₂,hx₃]; exact hi⟩
    exact hG.mono (fun y hy => by rwa [cotype_triple_eval1352] at hy)
  have H₁ := generic_forall hOne
  have H₂ := generic_forall (fun g => generic_forall (hTwo g))
  have H₃ := generic_forall hThree
  apply (H₁.and (H₂.and H₃)).mono
  rintro x ⟨hx₁,hx₂,hx₃⟩
  exact ⟨hx₁,hx₂,fun g => (cotype_triple_test1352 _ _ _
    (hx₁ g) (hx₁ (next g)) (hx₁ (out g))).mp (hx₃ g)⟩

#print axioms x2_cotype_common_physical1352
end RectangularH3.X2
