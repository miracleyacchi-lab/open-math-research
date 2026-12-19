import CoreFanBasicContactSelected516
import CoreFanContactTensorAmbient496
import CoreFanFoldedRankWindow524
import CoreFanFoldedActualQuotient526

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

/-- The basic w*m kernel contribution and g*H quotient contribution
inside the very same labelled tensor as the weighted bound. -/
theorem folded_actual_basic_lower526 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (U : Finset (Fin r)) (w g d : ℕ) (hw : U.card=w) (hProper : w<r)
    (hf : literalJac293 (literalMarkOf294 (x ∘ inc)) *ᵥ (fun p => eval x (f p))=0) :
    let u := x ∘ inc
    let m := literalMarkOf294 u
    let T := slices293 (fun p => eval x (f p))
    let R := rawRadialSpan313 u
    let S := extendedContact308 inc f x
    let B := actualContactPlane449 m T S R
    let Z := actualCoefficient460 inc f x
    finrank ℂ (Z ∅)=g+w →
    (∀ i, finrank ℂ (Z {i})=g) →
    (∀ i, finrank ℂ (B i)=d) →
    (⨆ j : {j : Fin r // j∉U}, B j.val)=⊤ →
    (∀ j∉U, ((foldedProjectedColumn522 inc f j U).map (eval x)).rank=w) →
    g*finrank ℂ (S.map R.mkQ)+w*d≤
      finrank ℂ (labelledContactTensor403 (fun j => Z {j}) B) := by
  classical
  dsimp only
  intro hZ hZi hB hOut hTest
  let u := x ∘ inc
  let m := literalMarkOf294 u
  let T := slices293 (fun p => eval x (f p))
  let R := rawRadialSpan313 u
  let S := extendedContact308 inc f x
  let B := actualContactPlane449 m T S R
  let Z := actualCoefficient460 inc f x ∅
  let A := outerPairPlane449 m Z
  have hAxis (i : Fin r) : (A i).map Z.subtype=actualCoefficient460 inc f x {i} :=
    actual_outer_axis492 inc f x i
  obtain ⟨hSup,hMark⟩ := folded_actual_mark_local513 inc f x hf
  let F (i : U) : Z := ⟨T *ᵥ m.z i.val,hSup ⟨m.z i.val,rfl⟩⟩
  have hSel (i : U) : F i∈A i.val := by
    have hmem := hMark i.val
    change (F i : Fin a × Fin b → ℂ)∈actualCoefficient460 inc f x {i.val} at hmem
    rw [← hAxis i.val] at hmem
    obtain ⟨v,hv,he⟩ := hmem
    exact (Subtype.ext he) ▸ hv
  let L (i : Fin r) := (fixedPairMatrix364 m i).mulVecLin.comp Z.subtype
  have hProj (i : Fin r) (hi : i∉U) : LinearIndependent ℂ (L i ∘ F) :=
    (folded_projected_rank_iff524 inc f x i U).mp (by rw [hw]; exact hTest i hi)
  have houtside : ∃ i : Fin r, i∉U := by
    by_contra! hn
    have hh : U=Finset.univ := Finset.eq_univ_of_forall hn
    rw [hh,Finset.card_univ,Fintype.card_fin] at hw
    omega
  obtain ⟨i,hi⟩ := houtside
  have hF : LinearIndependent ℂ F := LinearIndependent.of_comp (L i) (hProj i hi)
  have hQ (i : {i : Fin r // i∉U}) :
      Function.Surjective ((Submodule.span ℂ (Set.range F)).mkQ.domRestrict (A i.val)) := by
    exact folded_actual_quotient526 inc f x i.val F (hProj i.val i.property) (by
      rw [Fintype.card_coe,hw,hZi i.val]
      exact hZ)
  have h := basic_contact_selected516 A B U F g d hF hSel (by simpa only [hw] using hZ)
    (fun i => hB i.val) hOut hQ
  rw [contact_tensor_axis_rank496 Z.subtype Subtype.val_injective A B] at h
  have hAA : (fun i => (A i).map Z.subtype)=fun i => actualCoefficient460 inc f x {i} :=
    funext hAxis
  rw [hAA,hw] at h
  exact h

#print axioms folded_actual_basic_lower526
end
end RectangularH3.FortyEight.SmallWide
