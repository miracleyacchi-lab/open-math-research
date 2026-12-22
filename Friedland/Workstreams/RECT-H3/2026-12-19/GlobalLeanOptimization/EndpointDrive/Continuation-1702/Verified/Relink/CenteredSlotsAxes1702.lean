import CenteredLocal119

namespace RectangularH3.Centered
open Packet Matrix MvPolynomial
noncomputable section
variable {a b c r m n : ℕ} {L : Motion a r} {g : Fin a}

theorem all_axes (S : Submodule ℂ (Ambient a b c)) (w : Coords c)
    (h : ∀ j, box (axis g) (axis j) w ∈ S) (u : Coords b) :
    box (axis g) u w ∈ S := by
  have he : (∑ j, u j • axis j) = u := by funext p; simp [Finset.sum_apply,axis]
  change middleBox (axis g) w u ∈ S
  rw [←he,map_sum]
  simp_rw [map_smul]
  exact S.sum_mem fun i _ => S.smul_mem _ (h i)

theorem complete_middle (S : Submodule ℂ (Ambient a b c)) (w : Coords c)
    (U : Matrix (Fin m) (Fin b) ℂ) (F : Matrix (Fin b) (Fin (b-m)) ℂ)
    (hF : QuotientSplit U F) (ho : ∀ i, box (axis g) (U i) w ∈ S)
    (Y : Matrix (Fin n) (Fin b) ℂ) (hy : ∀ i, box (axis g) (Y i) w ∈ S)
    (hf : Function.Surjective (fun u => vecMul u (Y * F))) (v : Coords b) :
    box (axis g) v w ∈ S := by
  obtain ⟨u,hu⟩ := hf (vecMul v F)
  dsimp only at hu
  have hk : vecMul (v - vecMul u Y) F = 0 := by
    rw [sub_vecMul,vecMul_vecMul,hu,sub_self]
  obtain ⟨l,hl⟩ := (hF.exact _).mp hk
  have key : v = vecMul l U + vecMul u Y := by rw [hl,sub_add_cancel]
  change middleBox (axis g) w v ∈ S
  rw [key,map_add,expand_rows,expand_rows,map_sum,map_sum]
  simp_rw [map_smul]
  exact S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (ho i))
    (S.sum_mem fun i _ => S.smul_mem _ (hy i))


end
end RectangularH3.Centered
