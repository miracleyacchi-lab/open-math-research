import X2ActualNormalizedReceiver0203
import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.X2
open LinearMap

variable {K G I₀ J₀ J : Type*} [Field K] [DecidableEq J₀]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

local notation "F" => Site0203 B Q T

/-- Only the two protected banks receive new third coordinates, indexed
by their original literal sites. All other record fields, including the
whole physical y table and every compensation vector, are unchanged. -/
noncomputable def cotypeOriginalThirdSeed1702 [DecidableEq G]
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (g p : G)
    (e : J₀ ≃ (F g ⊕ F p) ⊕ J) :
    X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
  { A with donor := fun u =>
      { A.donor u with z := fun l =>
          if hg : u = g then Pi.single (e.symm (.inl (.inl (hg ▸ l)))) 1
          else if hp : u = p then Pi.single (e.symm (.inl (.inr (hp ▸ l)))) 1
          else (A.donor u).z l } }

/-- The protected coordinates are the top of the exact same two-bank
split, not separate pivots inferred from dimension alone. -/
def cotypeOriginalThirdSplit1702 (g p : G) (e : J₀ ≃ (F g ⊕ F p) ⊕ J) :
    ZTopSplit0203 K B Q T g p J₀ J :=
  (LinearEquiv.funCongrLeft K K e.symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (F g ⊕ F p) J K K)

theorem cotype_original_third_seed1702 [DecidableEq G]
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (g p : G) (hgp : g ≠ p)
    (e : J₀ ≃ (F g ⊕ F p) ⊕ J) :
    let A' := cotypeOriginalThirdSeed1702 A g p e
    Function.Bijective (frameTop0203 (cotypeOriginalThirdSplit1702 g p e)
      (nativeZUsed0203 A' g p)) ∧
    (∀u l,(A'.donor u).y l=(A.donor u).y l) ∧
    (∀u,u ≠ g → u ≠ p → (A'.donor u).z = (A.donor u).z) := by
  classical
  intro A'
  let j : F g ⊕ F p ↪ J₀ :=
    ⟨fun l => e.symm (.inl l), fun _ _ h => Sum.inl.inj (e.symm.injective h)⟩
  have hz : Sum.elim (A'.donor g).z (A'.donor p).z = fun l => Pi.single (j l) (1 : K) := by
    funext l
    rcases l with l | l
    · simp [A',cotypeOriginalThirdSeed1702,j]
      rfl
    · simp [A',cotypeOriginalThirdSeed1702,j,hgp.symm]
      rfl
  refine ⟨?_,fun _ _ => rfl, fun u hg hp => ?_⟩
  · have hi : (frameTop0203 (cotypeOriginalThirdSplit1702 g p e)
        (nativeZUsed0203 A' g p) : (F g ⊕ F p → K) →ₗ[K] (F g ⊕ F p → K)) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      funext l
      change nativeZUsed0203 A' g p v (j l) = v l
      rw [nativeZUsed0203,hz]
      simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Pi.single_apply,j.injective.eq_iff,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [hi]
    exact Function.bijective_id
  · funext l
    simp [A',cotypeOriginalThirdSeed1702,hg,hp]

#print axioms cotype_original_third_seed1702
end RectangularH3.X2
