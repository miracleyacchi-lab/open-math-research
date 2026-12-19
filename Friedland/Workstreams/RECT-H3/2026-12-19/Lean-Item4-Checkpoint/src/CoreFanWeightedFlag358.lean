import CoreFanWeightedContact357
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Rank-nullity bookkeeping for the true descending coefficient flag
and the induced descending filtration on the contact tensor space. -/
namespace RectangularH3.FortyEight.SmallWide
open Module
open scoped BigOperators

theorem fan_contact_finite_rank_diff_sum358 (f : ℕ → ℝ) (K : ℕ) :
    (∑ i ∈ Finset.range K, (f i - f (i+1)))=f 0-f K := by
  rw [Finset.sum_sub_distrib, fan_contact_shift_sum357]
  ring

theorem fan_contact_zero_loss_actual_flag358
    {𝕜 V S W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [AddCommGroup S] [Module 𝕜 S] [FiniteDimensional 𝕜 S]
    [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]
    (K w g m : ℕ) (Z : ℕ → Submodule 𝕜 V)
    (D : ℕ → Submodule 𝕜 S) (M : ℕ → Submodule 𝕜 W)
    (hZ : Antitone Z)
    (hZend : Z K=⊥)
    (hZS : finrank 𝕜 (Z 0)=w+g)
    (hZ1 : finrank 𝕜 (Z 1)=g)
    (hΔ : ∀ i<K, ((finrank 𝕜 (Z (i+1)):ℝ)-finrank 𝕜 (Z (i+2))) ≤
        (finrank 𝕜 (Z i):ℝ)-finrank 𝕜 (Z (i+1)))
    (hExact : ∀ i<K, Z i≠⊥ → i*m≤finrank 𝕜 (D i))
    (hgraded : ∀ i<K,
        ((finrank 𝕜 (Z i):ℝ)-finrank 𝕜 (Z (i+1)))*finrank 𝕜 (D i)+
        ((finrank 𝕜 (Z (i+1)):ℝ)-finrank 𝕜 (Z (i+2)))*
          ((finrank 𝕜 S:ℝ)-finrank 𝕜 (D i)) ≤
        (finrank 𝕜 (M i):ℝ)-finrank 𝕜 (M (i+1))) :
    g*finrank 𝕜 S+g*m≤finrank 𝕜 (M 0) := by
  let F (i : ℕ) : ℝ := finrank 𝕜 (Z i)
  let G (i : ℕ) : ℝ := finrank 𝕜 (M i)
  let Δ (i : ℕ) : ℝ := F i-F (i+1)
  have hZnext : Z (K+1)=⊥ :=
    le_bot_iff.mp ((hZ (Nat.le_succ K)).trans (le_of_eq hZend))
  have hΔK : Δ K=0 := by
    change (finrank 𝕜 (Z K):ℝ)-finrank 𝕜 (Z (K+1))=0
    rw [hZend,hZnext,sub_self]
  have hΔ0 : Δ 0=w := by
    dsimp [Δ,F]
    rw [hZS,hZ1]
    push_cast; ring
  have htotal : (∑ i ∈ Finset.range K, Δ i)=(w:ℝ)+g := by
    change (∑ i ∈ Finset.range K, (F i-F (i+1))) = _
    rw [fan_contact_finite_rank_diff_sum358]
    simp [F,hZS,hZend,Nat.cast_add]
  have hNZ : ∀ i<K, Δ (i+1)<Δ i → (i:ℝ)*m≤finrank 𝕜 (D i) := by
    intro i hi hlt
    have hn : Z i≠⊥ := by
      intro he
      have hn₁ : Z (i+1)=⊥ :=
        le_bot_iff.mp ((hZ (Nat.le_succ i)).trans (le_of_eq he))
      have hn₂ : Z (i+2)=⊥ :=
        le_bot_iff.mp ((hZ (Nat.le_succ (i+1))).trans (le_of_eq hn₁))
      change (finrank 𝕜 (Z (i+1)):ℝ)-finrank 𝕜 (Z (i+2)) <
        (finrank 𝕜 (Z i):ℝ)-finrank 𝕜 (Z (i+1)) at hlt
      rw [he,hn₁,hn₂,sub_self] at hlt
      exact (lt_irrefl 0) hlt
    exact_mod_cast hExact i hi hn
  have hsum :
      (∑ i ∈ Finset.range K, (Δ i*finrank 𝕜 (D i)+Δ (i+1)*
        ((finrank 𝕜 S:ℝ)-finrank 𝕜 (D i))))≤ G 0 := by
    calc
      _ ≤ ∑ i ∈ Finset.range K, (G i-G (i+1)) :=
        Finset.sum_le_sum fun i hi => hgraded i (Finset.mem_range.mp hi)
      _ = G 0-G K := fan_contact_finite_rank_diff_sum358 _ _
      _ ≤ G 0 := sub_le_self _ (Nat.cast_nonneg _)
  have hb := fan_contact_zero_loss_layer_sum357 K Δ
    (fun i => (finrank 𝕜 (D i):ℝ)) w g (finrank 𝕜 S) m (G 0)
    hΔ0 hΔK htotal hΔ hNZ hsum
  change (g:ℝ)*finrank 𝕜 S+(g:ℝ)*m≤finrank 𝕜 (M 0) at hb
  exact_mod_cast hb

#print axioms fan_contact_finite_rank_diff_sum358
#print axioms fan_contact_zero_loss_actual_flag358
end RectangularH3.FortyEight.SmallWide
