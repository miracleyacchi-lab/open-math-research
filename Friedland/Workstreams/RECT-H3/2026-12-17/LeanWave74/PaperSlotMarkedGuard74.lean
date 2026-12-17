import PaperSmallSlotDominance65
import PaperCoreBijectiveOpen68
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper

noncomputable def markedSlot74 (i : Fin 6) : SlotC →ₗ[ℂ] SpaceC :=
  (directionFrame (Fin.castAdd 20 i)).toLinearMap.comp (LinearMap.inr ℂ CoreC SlotC)

noncomputable def markedMatrix74 (i : Fin 6) : Matrix (Fin 10) (Fin 10) (MvPolynomial RecordIdx ℂ) :=
  Matrix.of fun j k =>
    MvPolynomial.C (scalarPartial (Fin.castAdd 20 i) (Pi.single k 1) j) +
      ∑ n : Fin 20,
        MvPolynomial.C ((seedFrame.symm (markedSlot74 i (Pi.single k 1))).1 (moveLabel n)) *
          MvPolynomial.X (n,j)

theorem markedMatrix_eval74 (i : Fin 6) (r : RecordIdx → ℂ) :
    (markedMatrix74 i).map (MvPolynomial.eval r) =
      LinearMap.toMatrix' ((evalPsi (readRecord r)).comp (markedSlot74 i)) := by
  ext j k
  rw [Matrix.map_apply,LinearMap.toMatrix'_apply]
  change MvPolynomial.eval r (markedMatrix74 i j k) =
    evalPsi (readRecord r) (markedSlot74 i (Pi.single k 1)) j
  simp only [markedMatrix74,Matrix.of_apply,map_add,map_sum,map_mul,MvPolynomial.eval_C,
    MvPolynomial.eval_X,evalPsi_apply,responseCoeffs_apply,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,readRecord,scalarPartial_apply]
  rfl

theorem markedMatrix_zero74 (i : Fin 6) :
    (markedMatrix74 i).map (MvPolynomial.eval (0 : RecordIdx → ℂ)) =
      LinearMap.toMatrix' (scalarPartial (Fin.castAdd 20 i)) := by
  ext j k
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply]
  simp [markedMatrix74]

noncomputable def markedGuard74 : MvPolynomial RecordIdx ℂ := ∏ i : Fin 6, (markedMatrix74 i).det

theorem markedGuard_nonzero74 : markedGuard74 ≠ 0 := by
  have he : MvPolynomial.eval (0 : RecordIdx → ℂ) markedGuard74 ≠ 0 := by
    rw [markedGuard74, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [RingHom.map_det]
    change ((markedMatrix74 i).map (MvPolynomial.eval (0 : RecordIdx → ℂ))).det ≠ 0
    rw [markedMatrix_zero74]
    apply (endMatrix_det_ne_zero_iff68 _).2
    exact relativeRight_bijective seedFrame (directionFrame (Fin.castAdd 20 i))
      (seed_agreement (Fin.castAdd 20 i))
  intro h
  exact he (by rw [h,map_zero])

theorem markedGuard_onto74 (r : RecordIdx → ℂ) (hr : MvPolynomial.eval r markedGuard74 ≠ 0) :
    ∀ i : Fin 6, Function.Surjective ((evalPsi (readRecord r)).comp (markedSlot74 i)) := by
  intro i
  rw [markedGuard74,map_prod] at hr
  have he := Finset.prod_ne_zero_iff.mp hr i (Finset.mem_univ _)
  rw [RingHom.map_det] at he
  change ((markedMatrix74 i).map (MvPolynomial.eval r)).det ≠ 0 at he
  rw [markedMatrix_eval74] at he
  exact ((endMatrix_det_ne_zero_iff68 _).mp he).2

theorem scalar_records_all_marks74 (p : MvPolynomial RecordIdx ℂ) (hp : p ≠ 0) :
    ∃ r ∈ scalarRecords, MvPolynomial.eval r p ≠ 0 ∧
      ∀ i : Fin 6, Function.Surjective ((evalPsi (readRecord r)).comp (markedSlot74 i)) := by
  obtain ⟨r,hr,hn⟩ := scalar_records_dominate (p*markedGuard74) (mul_ne_zero hp markedGuard_nonzero74)
  rw [map_mul,mul_ne_zero_iff] at hn
  exact ⟨r,hr,hn.1,markedGuard_onto74 r hn.2⟩

#print axioms scalar_records_all_marks74
end RectangularH3.Paper.SmallSeam
