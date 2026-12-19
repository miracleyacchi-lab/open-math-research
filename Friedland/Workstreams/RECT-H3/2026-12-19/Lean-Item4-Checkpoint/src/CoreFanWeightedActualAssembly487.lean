import CoreFanFlagRestriction485
import CoreFanWeightedRankSequence501

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct
noncomputable section

def flagTensorRestriction487 {K V S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
    (M : Submodule K (V ⊗[K] S)) (Z : Submodule K V) : Submodule K (Z ⊗[K] S) :=
  M.comap (Z.subtype.rTensor S)

theorem weighted_flag_step487 {K V S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (M : Submodule K (V ⊗[K] S)) (Z W W' : Submodule K V)
    (C : Submodule K S) (h : W≤Z)
    (hG :
      let T := W.comap Z.subtype
      let N := flagTensorRestriction487 M Z
      finrank K (↥Z ⧸ T)*finrank K C + (finrank K W-finrank K W')*finrank K (S ⧸ C) +
        finrank K ↥(N ⊓ range (T.subtype.rTensor S))≤finrank K N) :
    (finrank K Z-finrank K W)*finrank K C +
      (finrank K W-finrank K W')*(finrank K S-finrank K C) +
      finrank K (flagTensorRestriction487 M W)≤finrank K (flagTensorRestriction487 M Z) := by
  let T := W.comap Z.subtype
  have hT := T.finrank_quotient_add_finrank
  change _+finrank K T=finrank K Z at hT
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at hT
  have hQ : finrank K (↥Z ⧸ T)=finrank K Z-finrank K W := Nat.eq_sub_of_add_eq hT
  have hC : finrank K (S ⧸ C)=finrank K S-finrank K C :=
    Nat.eq_sub_of_add_eq C.finrank_quotient_add_finrank
  dsimp only at hG
  change finrank K (↥Z ⧸ T)*finrank K C + (finrank K W-finrank K W')*finrank K (S ⧸ C) +
    finrank K ↥(flagTensorRestriction487 M Z ⊓ range (T.subtype.rTensor S)) ≤ _ at hG
  rw [hQ,hC] at hG
  change _ + finrank K ↥(M.comap (Z.subtype.rTensor S) ⊓ range (T.subtype.rTensor S)) ≤ _ at hG
  rw [weighted_nested_comap_step485 M W Z h] at hG
  exact hG

theorem weighted_restriction_le487 {K V S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (M : Submodule K (V ⊗[K] S)) (Z : Submodule K V) :
    finrank K (flagTensorRestriction487 M Z)≤finrank K M := by
  have h := fan_weighted_nested_grade_rank379 Z (LinearMap.id : (V ⊗[K] S) →ₗ[K] (V ⊗[K] S)) M
  simp only [LinearMap.id_comp] at h
  exact h.symm.le.trans (Submodule.finrank_mono inf_le_left)

theorem weighted_real_step487 (z z₁ z₂ b d r r₁ : ℕ)
    (h₁ : z₁≤z) (h₂ : z₂≤z₁) (hb : d≤b)
    (h : (z-z₁)*d+(z₁-z₂)*(b-d)+r₁≤r) :
    ((z:ℝ)-z₁)*d+((z₁:ℝ)-z₂)*(b-d) ≤ (r:ℝ)-r₁ := by
  have h' : (((z-z₁)*d+(z₁-z₂)*(b-d)+r₁ : ℕ):ℝ) ≤ r := by exact_mod_cast h
  push_cast [Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub hb] at h'
  exact le_sub_iff_add_le.mpr h'

set_option maxHeartbeats 400000 in
theorem weighted_actual_filtration487
    {K V S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (M : Submodule K (V ⊗[K] S)) (n w g m : ℕ)
    (Z : ℕ → Submodule K V) (C : ℕ → Submodule K S)
    (hZ : Antitone Z) (hEnd : Z n=⊥)
    (h0 : finrank K (Z 0)=w+g) (h1 : finrank K (Z 1)=g)
    (hMono : ∀ i<n, (finrank K (Z (i+1)):ℝ)-finrank K (Z (i+2)) ≤
      (finrank K (Z i):ℝ)-finrank K (Z (i+1)))
    (hExact : ∀ i<n, Z i≠⊥ → i*m≤finrank K (C i))
    (hGrade : ∀ i<n,
      let T := (Z (i+1)).comap (Z i).subtype
      let N := flagTensorRestriction487 M (Z i)
      finrank K (↥(Z i) ⧸ T)*finrank K (C i) +
        (finrank K (Z (i+1))-finrank K (Z (i+2)))*finrank K (S ⧸ C i) +
        finrank K ↥(N ⊓ range (T.subtype.rTensor S))≤finrank K N) :
    g*finrank K S+g*m≤ finrank K M := by
  let N (i : ℕ) := flagTensorRestriction487 M (Z i)
  have hReal (i : ℕ) (hi : i<n) :
      ((finrank K (Z i):ℝ)-finrank K (Z (i+1)))*finrank K (C i)+
      ((finrank K (Z (i+1)):ℝ)-finrank K (Z (i+2)))*
        ((finrank K S:ℝ)-finrank K (C i)) ≤
      (finrank K (N i):ℝ)-finrank K (N (i+1)) :=
    weighted_real_step487 (finrank K (Z i)) (finrank K (Z (i+1))) (finrank K (Z (i+2)))
      (finrank K S) (finrank K (C i)) (finrank K (N i)) (finrank K (N (i+1)))
      (Submodule.finrank_mono (hZ (Nat.le_succ i)))
      (Submodule.finrank_mono (hZ (Nat.le_succ (i+1))))
      (Submodule.finrank_le (C i))
      (weighted_flag_step487 M (Z i) (Z (i+1)) (Z (i+2)) (C i)
        (hZ (Nat.le_succ i)) (hGrade i hi))
  have hFinal : g*finrank K S+g*m≤ finrank K (N 0) :=
    fan_contact_zero_loss_rank_sequence501 n w g m Z C (fun i => finrank K (N i)) hZ hEnd h0 h1 hMono hExact hReal
  exact hFinal.trans (weighted_restriction_le487 M (Z 0))

#print axioms weighted_flag_step487
#print axioms weighted_actual_filtration487
end
end RectangularH3.FortyEight.SmallWide
