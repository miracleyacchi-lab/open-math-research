import CoreFanNativeShortPrefix499

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 1000000 in
theorem actual_native_plane_symmetry505 {a b c r : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0) :
    Generic (fun z : Arm293 a b c r ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=r) e
      let R := rawRadialSpan313 (z ∘ Sum.inl)
      let S := extendedContact308 Sum.inl f z
      let m := literalMarkOf294 (z ∘ Sum.inl)
      let T := slices293 (fun p => eval z (f p))
      let B := actualContactPlane449 m T S R
      ∃ d : ℕ, (∀ i, finrank ℂ (B i)=d) ∧ (∑ i,finrank ℂ (B i))=r*d) := by
  classical
  apply (actual_filtered_quotient_symmetry465 e hD).mono
  intro z hz
  dsimp only
  let f := fanRawWord307 (r:=r) e
  let R := rawRadialSpan313 (z ∘ Sum.inl)
  let S := extendedContact308 Sum.inl f z
  let m := literalMarkOf294 (z ∘ Sum.inl)
  let T := slices293 (fun p => eval z (f p))
  let B := actualContactPlane449 m T S R
  have hRead (i : Fin r) :
      finrank ℂ (B i) = finrank ℂ ↥((actualFilteredContact463 Sum.inl f z {i}).map R.mkQ) := by
    have hS : (⨆ j : (↑({i} : Finset (Fin r)) : Set (Fin r)), B j.val) = B i := by
      apply le_antisymm
      · apply iSup_le
        intro j
        have hj : j.val=i := Finset.mem_singleton.mp j.property
        exact hj.symm ▸ le_rfl
      · exact le_iSup (fun j : (↑({i} : Finset (Fin r)) : Set (Fin r)) => B j.val)
          ⟨i,Finset.mem_singleton_self i⟩
    have hQ := (actual_native_prefix_read499 Sum.inl f z {i}).2
    change finrank ℂ ↥(⨆ j : (↑({i} : Finset (Fin r)) : Set (Fin r)), B j.val) = _ at hQ
    rw [hS] at hQ
    have hF : actualFilteredContact463 Sum.inl f z {i} =
        filteredContactSpace461 (fun p => C (eval z (f p))) (z ∘ Sum.inl) {i} := by
      unfold actualFilteredContact463 filteredContactSpace461
      simp only [extendedBorder_eval308]
    rw [hF]
    exact hQ
  have hSym (i j : Fin r) : finrank ℂ (B i)=finrank ℂ (B j) := by
    rw [hRead i,hRead j]
    exact hz {i} {j} (by simp)
  by_cases hr : 0<r
  · let d := finrank ℂ (B ⟨0,hr⟩)
    have h (i : Fin r) : finrank ℂ (B i)=d := hSym i ⟨0,hr⟩
    refine ⟨d,h,?_⟩
    change (∑ i, finrank ℂ (B i))=r*d
    calc
      _ = ∑ _i : Fin r, d := Finset.sum_congr rfl (fun i _ => h i)
      _ = r*d := by simp
  · have hzero : r=0 := by omega
    subst r
    exact ⟨0,fun i => Fin.elim0 i,by simp⟩

#print axioms actual_native_plane_symmetry505
end
end RectangularH3.FortyEight.SmallWide
