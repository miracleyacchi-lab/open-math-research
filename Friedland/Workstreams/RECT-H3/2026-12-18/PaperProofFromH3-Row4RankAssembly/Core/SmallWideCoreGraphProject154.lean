import SmallWideCoreLift152
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

abbrev CoreArray154 (n q : G → ℕ) (p : ℕ) := Fin p → Col149 n → Out149 q → ℂ

def graphProject154 (P : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ)) :
    CoreArray154 n q p →ₗ[ℂ] CoreArray154 n q p where
  toFun W i u := P i (W i u)
  map_add' W V := by funext i u; exact (P i).map_add _ _
  map_smul' c W := by funext i u; exact (P i).map_smul _ _

/-- Matrix units for the trace pairing, with row, input and output indices. -/
def coreProbe154 (i : Fin p) (u : Col149 n) (d : Out149 q) : CoreArray154 n q p :=
  Pi.single i (Pi.single u (Pi.single d 1))

theorem coreProbe_sum154 (W : CoreArray154 n q p) :
    (∑ i, ∑ u, ∑ d, W i u d • coreProbe154 i u d) = W := by
  classical
  funext i u d
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single d]
      · simp [coreProbe154]
      · intro d' _ hd'
        simp [coreProbe154,Pi.single_eq_of_ne (Ne.symm hd')]
      · simp
    · intro u' _ hu'
      simp [coreProbe154,Pi.single_eq_of_ne (Ne.symm hu')]
    · simp
  · intro i' _ hi'
    simp [coreProbe154,Pi.single_eq_of_ne (Ne.symm hi')]
  · simp

theorem core_trace_of_dual154 (f : CoreArray154 n q p →ₗ[ℂ] ℂ)
    (W : CoreArray154 n q p) :
    f W = coreTrace152 (fun i u d => f (coreProbe154 i u d)) W := by
  calc
    f W = f (∑ i, ∑ u, ∑ d, W i u d • coreProbe154 i u d) :=
      congrArg f (coreProbe_sum154 W).symm
    _ = _ := by simp [coreTrace152, mul_comm]

theorem graph_dual_rows154 (D : Blocks149 n q R p)
    (P : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ))
    (hOff : ∀ i : Fin p, k ≤ i.val → P i = 0)
    (hKill : ∀ i : Fin p, i.val < k → ∀ j, P i (D.globalF i j) = 0)
    (f : CoreArray154 n q p →ₗ[ℂ] ℂ) :
    let T : CoreArray154 n q p :=
      fun i u d => f (graphProject154 P (coreProbe154 i u d))
    (∀ i, k ≤ i.val → ∀ u d, T i u d = 0) ∧
    (∀ i, i.val < k → ∀ u j, ∑ d, T i u d * D.globalF i j d = 0) := by
  classical
  dsimp only
  constructor
  · intro i hi u d
    rw [show graphProject154 P (coreProbe154 i u d) = 0 by
      funext a j
      by_cases ha : a=i
      · subst a
        simp [graphProject154,hOff i hi]
      · simp [graphProject154,coreProbe154,Pi.single_eq_of_ne ha]]
    exact map_zero f
  · intro i hi u j
    let W : CoreArray154 n q p := Pi.single i (Pi.single u (D.globalF i j))
    have hW : graphProject154 P W = 0 := by
      funext a b
      by_cases ha : a=i
      · subst a
        by_cases hb : b=u
        · subst b
          simpa [W,graphProject154] using hKill i hi j
        · simp [W,graphProject154,Pi.single_eq_of_ne hb]
      · simp [W,graphProject154,Pi.single_eq_of_ne ha]
    have ht := core_trace_of_dual154 (f.comp (graphProject154 P)) W
    change f (graphProject154 P W) = _ at ht
    rw [hW,map_zero] at ht
    unfold coreTrace152 at ht
    rw [Finset.sum_eq_single i] at ht
    · rw [Finset.sum_eq_single u] at ht
      · simpa [W] using ht.symm
      · intro b _ hb
        simp [W,Pi.single_eq_of_ne hb]
      · simp
    · intro a _ ha
      simp [W,Pi.single_eq_of_ne ha]
    · simp

#print axioms graph_dual_rows154
end
end RectangularH3.FortyEight.SmallWide
