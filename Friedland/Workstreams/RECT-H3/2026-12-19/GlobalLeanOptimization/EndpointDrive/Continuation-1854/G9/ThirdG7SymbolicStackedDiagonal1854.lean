import ThirdG7PathStackedCoordinates1828
import ThirdG7ActualLinearChart1732
import ThirdG7RationalDiagonal1759
import ThirdG7ActualDiagonal1331

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I P Q S : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype P] [Fintype Q] [Fintype S] [DecidableEq S] {m : ℕ}

noncomputable def g7SymbolicStackedTest (d : MvPolynomial (Fin m) K)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (x : I → Localization.Away d) (j : {i // i ∉ Set.range c}) : Localization.Away d := by
  classical
  exact dotProduct x (g7RationalRepresentativeFill d A c 0 (Pi.single j 1))

/-- The literal residual right-diagonal equation over a fixed symbolic
stacked chart.  The left vector is already in the cumulative path ring;
the only supplied new right coordinates are the complement of the
actual selected diagonal pivot. The output recovers the whole right
physical vector, not merely a quotient class. -/
theorem g7_symbolic_paired_right_readback
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hp : IsUnit (A.submatrix id c).det)
    (U : Matrix Q I K) (p : P → I) (r : S → P ⊕ Q)
    (hA : A.map (g7PathEval d z hd) = (g7StackRows U p).submatrix r id)
    (hRank : (g7StackRows U p).rank = Fintype.card S)
    (hDet : ((g7StackRows U p).submatrix r c).det ≠ 0)
    (x : I → Localization.Away d) (y : (g7LiteralStacked U p).ker)
    (hxy : dotProduct (fun i => g7PathEval d z hd (x i)) y.val = 0)
    (j : {i // i ∉ Set.range c}) (hj : IsUnit (g7SymbolicStackedTest d A c x j))
    (w : {l : {i // i ∉ Set.range c} // l ≠ j} → Localization.Away d)
    (hw : ∀ l, g7PathEval d z hd (w l) = y.val l.val.val) :
    (fun i => g7PathEval d z hd
      (g7RationalRepresentativeFill d A c 0
        (g7RationalDiagonalFill d (g7SymbolicStackedTest d A c x) j hj w) i)) = y.val := by
  classical
  let f := g7PathEval d z hd
  let F := f.toRingHom
  let E := g7ActualStackedLinearChart U p r c hRank hDet
  let x' : I → K := fun i => f (x i)
  let H : ({i // i ∉ Set.range c} → K) →ₗ[K] K :=
    { toFun := fun z => dotProduct x' (E.symm z).val
      map_add' := by intro a b; rw [map_add]; exact dotProduct_add _ _ _
      map_smul' := by intro a b; rw [map_smul]; exact dotProduct_smul _ _ _ }
  have hz (w' : (g7LiteralStacked U p).ker) : A.map f *ᵥ w'.val = 0 := by
    have h0 := (g7_stacked_kernel_readback U p _).mp w'.property
    rw [hA]
    funext i
    exact congrFun h0 (r i)
  have h0 : (fun i : S => f ((0 : S → Localization.Away d) i)) = (0 : S → K) :=
    funext fun _ => map_zero f
  have hTest (k : {i // i ∉ Set.range c}) :
      f (g7SymbolicStackedTest d A c x k) = g7LinearCoeffs H k := by
    let y' := E.symm (Pi.single k (1 : K))
    have hcoord (l : {i // i ∉ Set.range c}) : (Pi.single k (1 : K) : {i // i ∉ Set.range c} → K) l = y'.val l := by
      change _ = E y' l
      rw [E.apply_symm_apply]
    have hw' (l : {i // i ∉ Set.range c}) :
        f ((Pi.single k (1 : Localization.Away d) : {i // i ∉ Set.range c} → Localization.Away d) l) = y'.val l := by
      rw [← hcoord l]
      by_cases h : l = k
      · subst l; simp
      · simp [h]
    have hread := g7_rational_representative_readback d z hd A c hp 0
      (Pi.single k 1) y'.val hw' (by
        change A.map f *ᵥ y'.val = (fun i : S => f ((0 : S → Localization.Away d) i))
        rw [h0]
        exact hz y')
    change F (dotProduct x (g7RationalRepresentativeFill d A c 0 (Pi.single k 1))) = _
    rw [RingHom.map_dotProduct]
    change dotProduct x' (fun i => f (g7RationalRepresentativeFill d A c 0 (Pi.single k 1) i)) = _
    rw [hread]
    change dotProduct x' (E.symm (Pi.single k 1)).val = _
    rw [g7LinearCoeffs, Pi.basisFun_apply]
    rfl
  have hEval : g7Dot (g7LinearCoeffs H) (E y) = 0 := by
    rw [← g7_diagonal_in_actual_frame]
    change dotProduct x' (E.symm (E y)).val = 0
    simpa only [E.symm_apply_apply] using hxy
  have hPiv : g7LinearCoeffs H j ≠ 0 := by
    rw [← hTest j]
    exact isUnit_iff_ne_zero.mp (hj.map f)
  have hEq := g7_rational_diagonal_readback d z hd _ j hj w
  have hCoeff : (fun k => f (g7SymbolicStackedTest d A c x k)) = g7LinearCoeffs H :=
    funext hTest
  have hSlots : (fun l => f (w l)) = fun l => E y l.val := funext hw
  have hY : (fun k => f (g7RationalDiagonalFill d (g7SymbolicStackedTest d A c x) j hj w k)) =
      E y := by
    change (fun k => f (g7RationalDiagonalFill d (g7SymbolicStackedTest d A c x) j hj w k)) =
      g7OnePivot (fun k => f (g7SymbolicStackedTest d A c x k)) j (fun l => f (w l)) at hEq
    rw [hCoeff,hSlots] at hEq
    exact hEq.trans (g7_onePivot_readback _ _ _ hPiv hEval)
  apply g7_rational_representative_readback d z hd A c hp 0 _ y.val
  · intro k
    exact congrFun hY k
  · change A.map f *ᵥ y.val = (fun i : S => f ((0 : S → Localization.Away d) i))
    rw [h0]
    exact hz y

#print axioms g7_symbolic_paired_right_readback
end RectangularH3.ThirdG9
