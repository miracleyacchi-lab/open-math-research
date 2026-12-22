import X2PairBanksReadback0134
import X2MarkedDiagonal1352
import Mathlib.Data.Complex.Basic

namespace RectangularH3.X2
open LinearMap Submodule Module

variable {B E : Type} [Fintype B]

theorem x2_physical_pair_banks1858 (d r : ℕ) (hr : r ≤ d)
    (hbudget : 2*d-r ≤ Fintype.card B)
    (s : B ⊕ E → ℂ) (star : E)
    (hs : Function.Injective s) (hzero : ∀ q, s q ≠ 0) :
    ∃ W WP : Submodule ℂ (B ⊕ E → ℂ),
      (∀ x ∈ W, ∀ j : E, x (.inr j) = 0) ∧ WP ≤ W ∧
      finrank ℂ W = d ∧ finrank ℂ WP = d-r ∧
      Disjoint (WP.map (markedPhysicalDiagonal1352 s (s (.inr star)))) W ∧
      Disjoint (WP.map (markedPhysicalDiagonal1352 s (s (.inr star))))
        (W.map (markedPhysicalDiagonal1352 s 0)) := by
  classical
  let p := Fintype.card B
  let a := d-r
  let L := PairLabels0134 (Fin a) (Fin r) (Fin (p-(2*a+r)))
  have hcard : Fintype.card L = Fintype.card B := by
    simp only [L,PairLabels0134,Fintype.card_sum,Fintype.card_fin]
    change a+a+(r+(p-(2*a+r))) = p
    dsimp [a,p]
    omega
  let e : L ≃ B := Fintype.equivOfCardEq hcard
  let z : L → ℂ := fun i => s (.inl (e i))
  let F : (L → ℂ) →ₗ[ℂ] (B ⊕ E → ℂ) := {
    toFun x := Sum.elim (x ∘ e.symm) (fun _ => 0)
    map_add' := by intro x y; funext j; cases j <;> simp
    map_smul' := by intro c x; funext j; cases j <;> simp }
  have hf : Function.Injective F := by
    intro x y h
    funext i
    have ht := congrFun h (.inl (e i))
    change x (e.symm (e i)) = y (e.symm (e i)) at ht
    simpa only [Equiv.symm_apply_apply] using ht
  have hz : Function.Injective z := fun i j h => e.injective (Sum.inl.inj (hs h))
  have h0 : ∀ i : L, z i ≠ 0 := fun i => hzero (.inl (e i))
  have hstar : ∀ i : L, z i ≠ s (.inr star) := fun i h => Sum.inl_ne_inr (hs h)
  have ha : (0 : ℂ) ≠ s (.inr star) := (hzero (.inr star)).symm
  obtain ⟨hSub,hW,_,_,hSD,hS,hS0⟩ := actual_pair_banks_0134 z 0 (s (.inr star)) hz h0 hstar ha
  let V : Submodule ℂ (L → ℂ) := LinearMap.range (pairedFrame0134 (fun _ => 1))
  let VP : Submodule ℂ (L → ℂ) := LinearMap.range rawPairSubframe0134
  let W := V.map F
  let WP := VP.map F
  have hComm (t : ℂ) : (markedPhysicalDiagonal1352 s t).comp F =
      F.comp (coordinateDiagonal (slopeDiagonal0113 z t)) := by
    apply LinearMap.ext
    intro x
    funext q
    cases q with
    | inl b =>
      change (s (.inl b)-t)⁻¹ * x (e.symm b) = (s (.inl (e (e.symm b)))-t)⁻¹ * x (e.symm b)
      rw [Equiv.apply_symm_apply]
    | inr j => change (1 : ℂ) * 0 = 0; simp
  have hMap (S : Submodule ℂ (L → ℂ)) (t : ℂ) :
      (S.map F).map (markedPhysicalDiagonal1352 s t) =
      (S.map (coordinateDiagonal (slopeDiagonal0113 z t))).map F := by
    rw [← Submodule.map_comp F (markedPhysicalDiagonal1352 s t) S,
      ← Submodule.map_comp (coordinateDiagonal (slopeDiagonal0113 z t)) F S,hComm]
  have hRank (S : Submodule ℂ (L → ℂ)) : finrank ℂ (S.map F) = finrank ℂ S :=
    (Submodule.equivMapOfInjective F hf S).finrank_eq.symm
  have hWdim : finrank ℂ W = d := by
    change finrank ℂ (V.map F) = d
    rw [hRank]
    simpa [V,a, Nat.sub_add_cancel hr] using hW
  have hWPstar : finrank ℂ (WP.map (markedPhysicalDiagonal1352 s (s (.inr star)))) = d-r := by
    change finrank ℂ ((VP.map F).map _) = d-r
    rw [hMap,hRank]
    simpa [VP,a] using hSD
  have hinjS : Function.Injective (markedPhysicalDiagonal1352 s (s (.inr star))) :=
    (marked_physical_diagonal_read1352 s _ (fun j h => Sum.inl_ne_inr (hs h))).1
  have hWPdim : finrank ℂ WP = d-r :=
    ((Submodule.equivMapOfInjective _ hinjS WP).finrank_eq).trans hWPstar
  refine ⟨W,WP,?_,Submodule.map_mono hSub,hWdim,hWPdim,?_,?_⟩
  · intro x hx j
    obtain ⟨v,_,rfl⟩ := hx
    rfl
  · change Disjoint ((VP.map F).map _) (V.map F)
    rw [hMap]
    exact Submodule.disjoint_map hf hS.symm
  · change Disjoint ((VP.map F).map _) ((V.map F).map _)
    rw [hMap,hMap]
    exact Submodule.disjoint_map hf hS0.symm

#print axioms x2_physical_pair_banks1858
end RectangularH3.X2
