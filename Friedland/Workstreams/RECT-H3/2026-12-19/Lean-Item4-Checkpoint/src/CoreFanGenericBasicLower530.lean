import CoreFanFoldedGenericWitness528
import CoreFanFoldedMarkedRankTransport524
import CoreFanFoldedChooseSubset533
import CoreFanFoldedWidthDimension529
import CoreFanNativeCover515
import CoreFanNativePlaneSymmetry505
import CoreFanPhysicalWidthBranch510
import CoreFanOldRankPhysicalBound517
import CoreFanGenericRadialIndependent511
import CoreFanActualScalarDimensions513
import CoreFanCriticalComplementRoom520
import CoreFanExpectedCharge502

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
noncomputable section

set_option maxHeartbeats 600000 in
theorem folded_generic_basic_lower530 {a b c : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] (s : Strict a b c)
    (hc : L a b+2≤c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=expected a b c) e≠0)
    (hR : ∀ u : Arm293 a b c (expected a b c) → ℂ,
      ((literalJacPoly294 a b c (expected a b c)).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c (expected a b c) → ℂ, Function.Injective
      (((literalJacPoly294 a b c (expected a b c)).map (eval u)).submatrix _root_.id (e ∘ Sum.inl)).mulVec) :
    ∃ w g : ℕ, Generic (fun x : Arm293 a b c (expected a b c) ⊕ J → ℂ =>
      let r := expected a b c
      let f := fanRawWord307 (r:=r) e
      let u := x ∘ Sum.inl
      let m := literalMarkOf294 u
      let T := slices293 (fun p => eval x (f p))
      let R := rawRadialSpan313 u
      let S := extendedContact308 Sum.inl f x
      let B := actualContactPlane449 m T S R
      let Z := actualCoefficient460 Sum.inl f x
      finrank ℂ (Z ∅)=g+w ∧ (∀ i, finrank ℂ (Z {i})=g) ∧
      ∃ d : ℕ, (∀ i, finrank ℂ (B i)=d) ∧
        g*finrank ℂ (S.map R.mkQ)+w*d≤
          finrank ℂ (labelledContactTensor403 (fun i => Z {i}) B)) := by
  classical
  let r := expected a b c
  let f := fanRawWord307 (r:=r) e
  let A := Arm293 a b c r
  have hlt : L a b<c := by omega
  have hCnt := (critical_complement_room520 s hlt (w:=0) (g:=0) (H:=deficit a b c) (by simp)).1
  have hr : 0<r := by change c+1≤r at hCnt; omega
  have hcr : c≤r-1 := by change c+1≤r at hCnt; omega
  have hab := s.ordered₁
  have ha := s.first
  have hrab : r≤a*b := by
    have h := (expected_charge502 (c:=c) ha hab).1
    change deficit a b c + r=a*b at h
    omega
  obtain ⟨w,g,hW⟩ := actual_physical_width_branch510 e hD hr
  let p : Fin a := ⟨0,by omega⟩
  let q : Fin b := ⟨0,by omega⟩
  have hGood : Generic (fun x : A ⊕ J → ℂ =>
      literalJac293 (literalMarkOf294 (x ∘ Sum.inl)) *ᵥ (fun u => eval x (f u))=0) :=
    (fan_raw_word_den_open307 e hSeed).mono (fun x hx => (good_gram_basic510 e hR x hx).2)
  have hNull : Generic (fun x : A ⊕ J → ℂ =>
      ∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 (literalMarkOf294 (x ∘ Sum.inl)) i *
        slices293 (fun p => eval x (f p))).mulVecLin)) := by
    apply (hGood.and (fan_nonzero_pair_open313 (Sum.inl : A → A ⊕ J) p q)).mono
    intro x hx i
    exact (actual_old_rank_physical_bound517 Sum.inl f x i ⟨p,(hx.2 i).1⟩ ⟨q,(hx.2 i).2⟩ hx.1 hc).2
  have hImage : Generic (fun x : A ⊕ J → ℂ =>
      ∀ i, finrank ℂ ((actualCoefficient460 Sum.inl f x ∅).map
        (fixedPairMatrix364 (literalMarkOf294 (x ∘ Sum.inl)) i).mulVecLin)=w) := by
    apply hW.mono
    intro x hx i
    exact (folded_width_dimension529 Sum.inl f x i).trans (hx.2.2 i)
  have hHit := folded_generic_witness528 e hR hSeed hr hcr hNull hImage
  have hAll := folded_marked_ranks_all524 e hD hHit
  let μ : A ↪ A ⊕ J := Function.Embedding.inl
  refine ⟨w,g,?_⟩
  apply (((((hW.and hAll).and (actual_native_cover515 e hD)).and
    (actual_native_plane_symmetry505 e hD)).and (generic_radial_independent511 μ hrab)).and hGood).mono
  intro x hx
  obtain ⟨⟨⟨⟨⟨hWidth,hRank⟩,hCover⟩,hB⟩,hRad⟩,hJac⟩ := hx
  dsimp only
  let m := literalMarkOf294 (x ∘ Sum.inl)
  let T := slices293 (fun p => eval x (f p))
  let R := rawRadialSpan313 (x ∘ Sum.inl)
  let S := extendedContact308 Sum.inl f x
  let B := actualContactPlane449 m T S R
  let Z := actualCoefficient460 Sum.inl f x
  have hZ : finrank ℂ (Z ∅)=g+w := by
    have h := hWidth.1
    change finrank ℂ (Z (originalMarkedPrefix488 r 0))=w+g at h
    have h0 : originalMarkedPrefix488 r 0=∅ := by simp [originalMarkedPrefix488]
    rw [h0] at h
    exact h.trans (Nat.add_comm w g)
  have hZi (i : Fin r) : finrank ℂ (Z {i})=g := by
    have hh := actual_coefficient_physical_width509 Sum.inl f x i
    have hp := hWidth.2.2 i
    dsimp only at hh hp
    rw [hp] at hh
    change finrank ℂ (Z {i})+w=finrank ℂ (Z ∅) at hh
    omega
  have hH := actual_scalar_flag_dims513 Sum.inl f x hRad
  change finrank ℂ (Z ∅)+finrank ℂ (S.map R.mkQ)=deficit a b c at hH
  rw [hZ,Nat.add_comm g w] at hH
  obtain ⟨_,hRoom,hw⟩ := critical_complement_room520 s hlt hH
  obtain ⟨d,hD',_⟩ := hB
  exact ⟨hZ,hZi,d,hD',folded_choose_subset533 Sum.inl f x w g d hw hJac
    hZ hZi hD' hRoom hCover hRank⟩

#print axioms folded_generic_basic_lower530
end
end RectangularH3.FortyEight.SmallWide
