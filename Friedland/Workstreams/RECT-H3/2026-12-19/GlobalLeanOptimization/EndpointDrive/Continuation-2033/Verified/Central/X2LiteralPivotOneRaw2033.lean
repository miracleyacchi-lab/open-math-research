import X2ActualNormalizedReceiver0203
import X2NativeKernelFrame0203
import X2ActualWitnessTopSplit1949

namespace RectangularH3.X2
open Matrix Module LinearMap

variable {K G I₀ J₀ I J L : Type*} [Field K] [Infinite K]
variable [Fintype L] [Fintype I₀] [Fintype I]
variable {B Q T W WP WC : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]

/-- Actual head of one retained literal record: from its full g bank,
choose a common SY for that bank and the finite Hall g witnesses. No
cotype seed construction or Generic proof is imported here. -/
theorem x2_literal_pivot_one_raw2033
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (g p : G)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (hDim : finrank K (I₀ → K) = finrank K (Site0203 B Q T g → K) + finrank K (I → K))
    (Y : L → (Site0203 B Q T g → K) →ₗ[K] (I₀ → K))
    (hY : ∀ l,Function.Injective (Y l))
    (hF : Function.Injective (nativeFullY0203 (A.donor g)))
    (hZ : Function.Bijective (frameTop0203 SZ (nativeZUsed0203 A g p)))
    (hs : ∀u,Function.Injective (A.donor u).slope)
    (hA : ∀u (l : B u),(A.donor u).slope (.inl l) ≠ A.anchor u)
    (hB : ∀u (l : T u),(A.donor u).slope (.inr (.inr l)) ≠ A.anchor u) :
    ∃ SY : YTopSplit0203 K B Q T g I₀ I, NativePivotGuard0203 A g p SY SZ ∧
      ∀ l, Function.Bijective (frameTop0203 SY (Y l)) := by
  have hFull : nativeYMarked0203 A g = nativeFullY0203 (A.donor g) := by
    apply LinearMap.ext
    intro v
    funext r
    simp only [nativeYMarked0203,nativeFullY0203,Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  let Bnk : Option L → (Site0203 B Q T g → K) →ₗ[K] (I₀ → K) := fun l =>
    l.elim (nativeYMarked0203 A g) Y
  have hBnk (l : Option L) : Function.Injective (Bnk l) := by
    cases l with
    | none =>
      change Function.Injective (nativeYMarked0203 A g)
      rw [hFull]
      exact hF
    | some l => exact hY l
  obtain ⟨SY,hTop⟩ := actual_witness_top_split1858 Bnk none hBnk hDim
  exact ⟨SY,⟨hTop none,hZ,hs,hA,hB⟩,fun l => hTop (.some l)⟩

#print axioms x2_literal_pivot_one_raw2033
end RectangularH3.X2
