import X2CotypeFixedSourceCompletion1616
import X2CotypeBasicSlopeClear1419
import X2MarkedDiagonal1352

namespace RectangularH3.X2
open Matrix Submodule

universe v
variable {K B T A D : Type v} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype A] [Fintype D]

local notation "F" => (B ⊕ T)

/-- Choose a chart source from the actual marked W and W′. The star
diagonal is the real reciprocal on basic labels, extended by one on
extras, so no artificial pole at the original star is introduced. -/
theorem x2_cotype_fixed_marked_source1616
    (s : F → K) (star : T) (hs : ∀ i : B,s (.inl i) ≠ s (.inr star))
    (W₀ : Matrix F A K) (W₁ : Matrix A D K)
    (W O : Submodule K (F → K))
    (hW : ∀ i, W₀.col i ∈ W)
    (hO : ∀ i, markedPhysicalDiagonal1352 s (s (.inr star)) ((W₀*W₁).col i) ∈ O)
    (hw : LinearIndependent K W₀.col)
    (hwp : LinearIndependent K (W₀*W₁).col)
    (hDis : Disjoint W O)
    {U E : Type v} [Fintype U] [Fintype E]
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (hOut : Fintype.card D + Fintype.card U = Module.finrank K O) :
    let d := cotypeBasicCleared1419 (s ∘ Sum.inl) (s (.inr star))
    ∃ (RO : Matrix F U K) (RR : Matrix F E K),
      ((cotypeFullOutSource1444 W₀ W₁ d RO RR).submatrix id e).det ≠ 0 ∧
      (∀ j, RO.col j ∈ O) ∧
      (∀ i, ((diagonal d * (W₀*W₁)).col i) ∈ O) := by
  intro d
  let J := markedPhysicalDiagonal1352 s (s (.inr star))
  let Δ := cotypeBasicDelta1419 (s ∘ Sum.inl) (s (.inr star))
  obtain ⟨hΔ,hd⟩ := x2_cotype_basic_cleared_exact1419 (T:=T) (s ∘ Sum.inl) (s (.inr star)) hs
  have hJ : Function.Injective J := (marked_physical_diagonal_read1352 s (s (.inr star)) hs).1
  have he (i : D) : (diagonal d * (W₀*W₁)).col i = (Δ • J) ((W₀*W₁).col i) := by
    funext j
    change (diagonal d * (W₀*W₁)) j i = _
    rw [Matrix.diagonal_mul]
    change d j * ((W₀*W₁) j i) = Δ *
      (Sum.elim (fun b => (s (.inl b)-s (.inr star))⁻¹) (fun _ => 1) j * ((W₀*W₁) j i))
    let c : K := Sum.elim (fun b => (s (.inl b)-s (.inr star))⁻¹) (fun _ => 1) j
    let m : K := (W₀*W₁) j i
    change d j * m = Δ * (c * m)
    exact (congrArg (fun q : K => q * m) (show d j = Δ * c from hd j)).trans
      (mul_assoc Δ c m)
  have hi : Function.Injective (Δ • J) := by
    intro x y h
    apply hJ
    exact (smul_right_injective _ hΔ) h
  have hLI : LinearIndependent K (diagonal d * (W₀*W₁)).col := by
    have h := hwp.map' (Δ • J) (LinearMap.ker_eq_bot.mpr hi)
    have hf : (diagonal d * (W₀*W₁)).col = (Δ • J) ∘ (W₀*W₁).col := funext he
    rw [hf]
    exact h
  have hCleared (i : D) : ((diagonal d * (W₀*W₁)).col i) ∈ O :=
    (he i).symm ▸ O.smul_mem Δ (hO i)
  obtain ⟨RO,RR,hS,hR⟩ :=
    x2_cotype_fixed_source_completion1616 W₀ W₁ d W O hW hCleared hw hLI hDis e hOut
  exact ⟨RO,RR,hS,hR,hCleared⟩

#print axioms x2_cotype_fixed_marked_source1616
end RectangularH3.X2
