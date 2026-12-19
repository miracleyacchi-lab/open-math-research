import CoreFanFoldedActualBasicLower526
import CoreFanContactSymmetricCover514

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

/-- Taking the complement of a real selected set is justified by the
actual total contact rank, not a cardinal upper estimate for each plane. -/
theorem folded_choose_subset533 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (w g d : ℕ) (hw : w<r)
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
    finrank ℂ (S.map R.mkQ)≤r-w →
    (∀ U : Finset (Fin r), finrank ℂ (S.map R.mkQ)≤U.card → selectedContact514 B U=⊤) →
    (∀ (U : Finset (Fin r)) (j : Fin r), U.card=w → j∉U →
      ((foldedProjectedColumn522 inc f j U).map (eval x)).rank=w) →
    g*finrank ℂ (S.map R.mkQ)+w*d≤
      finrank ℂ (labelledContactTensor403 (fun j => Z {j}) B) := by
  classical
  dsimp only
  intro hZ hZi hB hRoom hCover hRank
  let u := x ∘ inc
  let m := literalMarkOf294 u
  let T := slices293 (fun p => eval x (f p))
  let R := rawRadialSpan313 u
  let S := extendedContact308 inc f x
  let B := actualContactPlane449 m T S R
  obtain ⟨U,_,hwU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin r)))
    (by simpa using hw.le)
  have hComp : finrank ℂ (S.map R.mkQ)≤(Uᶜ).card := by
    rw [Finset.card_compl,Fintype.card_fin,hwU]
    exact hRoom
  have he : selectedContact514 B Uᶜ=(⨆ i : {i : Fin r // i∉U}, B i.val) := by
    unfold selectedContact514
    apply le_antisymm
    · exact iSup_le (fun i => le_iSup (fun j : {j : Fin r // j∉U} => B j.val)
        ⟨i.val,Finset.mem_compl.mp i.property⟩)
    · exact iSup_le (fun i => le_iSup (fun j : ↥(Uᶜ) => B j.val)
        ⟨i.val,Finset.mem_compl.mpr i.property⟩)
  have hOut : (⨆ i : {i : Fin r // i∉U}, B i.val)=⊤ := he.symm.trans (hCover (Uᶜ) hComp)
  exact folded_actual_basic_lower526 inc f x U w g d hwU hw hf
    hZ hZi hB hOut (fun j hj => hRank U j hwU hj)

#print axioms folded_choose_subset533
end
end RectangularH3.FortyEight.SmallWide
