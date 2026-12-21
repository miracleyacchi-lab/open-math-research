import SharedSpineActualStaticSupportRankReadback
import SharedSpineActualRawNormalTensor
import SharedSpineActualCase3aDefect

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

private theorem raw_eval_coordinate {a b c : ℕ} (N : RawIndex a b c → ℂ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    rawNormal N (Pi.single k 1) (radial (Pi.single i 1) (Pi.single j 1)) = N (i,j,k) := by
  rw [rawNormal_apply,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [radial,Pi.single_apply,eq_comm]

/-- The selected literal maximum has positive local support rank; rank zero at
the same physical point would force every element of the original kernel to vanish. -/
theorem higher_actual_positive_support1828
    {a b c r w p : ℕ} {I : Type} [Fintype I]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin a) (pb : Fin b) (hy : ∀ i, y i pb ≠ 0)
    (bU : Basis I ℂ (rawPairZeroChart pa pb)) (N : RawIndex a b c → ℂ)
    (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (hW : ∀ i, (actual_static_support_restriction N (x i) (y i)
      (fun t => (bU t).val)).rank = w)
    (hSpanX : Submodule.span ℂ (Set.range x) = ⊤)
    (hp : finrank ℂ (LinearMap.range (rawNormal N)) = p)
    (hMaxN : ∀ N', originalNormalMatrix x y z *ᵥ N' = 0 →
      finrank ℂ (LinearMap.range (rawNormal N')) ≤ p)
    (hn : ¬ GridSpan a b c r) : 0 < w := by
  classical
  let U := rawPairZeroChart pa pb
  by_contra! h0
  have h0' : w = 0 := by omega
  have hNN (e : Fin c → ℂ) (i : Fin r) (Y' : Fin b → ℂ) :
      rawNormal N e (radial (x i) Y') = 0 := by
    let F := ((pairDLinear (x i) (y i)).comp U.subtype).dualMap.comp (rawNormal N)
    have hRF : finrank ℂ (LinearMap.range F) = 0 := by
      rw [← actual_static_support_restriction_rank_eq _ _ _ U bU,hW i,h0']
    have hF : F = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hRF)
    let lambda0 := Y' pb / y i pb
    let Y₀ := Y' - lambda0 • y i
    let ρ : U := ⟨(0,Y₀), ⟨rfl,by change Y' pb - lambda0 * y i pb = 0; dsimp only [lambda0]; rw [div_mul_cancel₀ _ (hy i),sub_self]⟩⟩
    have he : rawNormal N e (radial (x i) Y₀) = 0 := by
      have hh := DFunLike.congr_fun (DFunLike.congr_fun hF e) ρ
      change rawNormal N e (pairD (x i) 0 (y i) Y₀) = 0 at hh
      have hEq : pairD (x i) 0 (y i) Y₀ = radial (x i) Y₀ := by funext j l; simp [pairD,radial]
      exact hEq ▸ hh
    have hrad := (Submodule.mem_dualAnnihilator _).mp
      (actual_raw_normal_kills_radials x y z N hN e) _ (Submodule.subset_span ⟨i,rfl⟩)
    have hsum : radial (x i) Y₀ + lambda0 • radial (x i) (y i) = radial (x i) Y' := by
      funext j l
      simp [Y₀,radial]
      ring
    rw [← hsum,map_add,map_smul,he,hrad,smul_zero,add_zero]
  have hz (e : Fin c → ℂ) (x' : Fin a → ℂ) (y' : Fin b → ℂ) :
      rawNormal N e (radial x' y') = 0 := by
    have hx' : x' ∈ Submodule.span ℂ (Set.range x) := by rw [hSpanX]; trivial
    induction hx' using Submodule.span_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact hNN e i y'
    | zero => rw [show radial (0 : Fin a → ℂ) y' = 0 by funext i j; simp [radial],map_zero]
    | add x₁ x₂ _ _ h₁ h₂ =>
      rw [show radial (x₁+x₂) y' = radial x₁ y'+radial x₂ y' by funext j l; simp [radial,add_mul],
        map_add,h₁,h₂,add_zero]
    | smul q₀ x' _ h' =>
      rw [show radial (q₀ • x') y' = q₀ • radial x' y' by funext j l; simp [radial,mul_assoc],
        map_smul,h',smul_zero]
  have hNz : N = 0 := by
    funext ⟨i,j,l⟩
    change N (i,j,l)=0
    rw [← raw_eval_coordinate N i j l]
    exact hz _ _ _
  have hpz : p = 0 := by
    have hp' : finrank ℂ (LinearMap.range (rawNormal N)) = p := hp
    have hzN : rawNormal (0 : RawIndex a b c → ℂ) = 0 := by
      apply LinearMap.ext
      intro K
      apply LinearMap.ext
      intro W
      change rawNormal (0 : RawIndex a b c → ℂ) K W = 0
      rw [rawNormal_apply]
      simp
    rw [hNz,hzN,LinearMap.range_zero,finrank_bot] at hp'
    exact hp'.symm
  apply hn
  apply grid_of_original_normal_ker_bot x y z
  apply le_antisymm _ bot_le
  intro N₁ hN₁
  have hRank₁ := hMaxN N₁ (LinearMap.mem_ker.mp hN₁)
  rw [hpz] at hRank₁
  have hMap : rawNormal N₁ = 0 := LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hRank₁))
  change N₁=0
  funext ⟨i,j,l⟩
  change N₁ (i,j,l)=0
  rw [← raw_eval_coordinate N₁ i j l,hMap]
  rfl

#print axioms higher_actual_positive_support1828
end RectangularH3.SharedSpine.Literal
