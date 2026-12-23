import EvenDivisorFixedPrefixGuard1442
import EvenDivisorFixedPrefixTail1442
import Mathlib.Algebra.CharZero.Infinite
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- All slopes, ordinary span, GP and every maximally chosen extra
prefix are now consumed on the actual common quotient and marked
prefix. The last remaining inputs are the real marked solution-space
budget and the initial two tests, which must come from the physical
marked interpolation (§6.159) on these same coordinates. -/
theorem generic_even_actual_tail1442 {m N l B k:ℕ} (hk:0<k) (hb:k<B)
    (hN:l+(k-1)/2≤m+N) :
    Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p0:NormalRaw1442 m l B→ℂ=>
        ∀ D:Submodule ℂ (Form1442 l k),Module.finrank ℂ D≤2*N→
        (∀ (F:D) i,
          dotProduct (F.val (normalRawZ1442 p0 i))
            (evenPencilBlock1442 (rawP1302 z) 0*ᵥnormalRawY1442 p0 i)=0 ∧
          dotProduct (F.val (normalRawZ1442 p0 i))
            (evenPencilBlock1442 (rawP1302 z) 1*ᵥnormalRawY1442 p0 i)=0) →
        Generic (fun p:NormalRaw1442 N l B→ℂ=>
          prefixSolution1442 D
            (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
            (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
            (normalRawZ1442 p) (normalRawY1442 p) N=⊥))) := by
  apply ((generic_all_slopes1442 hk hb).and
    (generic_fixed_prefix_guard1442 (m:=m) (N:=N) (l:=l) hb)).mono
  intro z hz
  let P:=(evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
  let Q:=(evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
  have hP:Function.Surjective P:=hz.1.1
  have hPQ (c:ℂ):Function.Surjective (Q-c • P) := by
    have h:⇑(Q-c • P)=(evenPencilBlock1442 (rawP1302 z) 1-c • evenPencilBlock1442 (rawP1302 z) 0).mulVec := by
      funext v
      simp [P,Q,Matrix.sub_mulVec,Matrix.smul_mulVec]
    rw [h]
    exact hz.1.2 c
  apply hz.2.mono
  intro p0 hp0 D hInit hFirst
  exact ordinary_tail_fixed_prefix1442 hk D P Q hP hPQ (normalRawZ1442 p0)
    (normalRawY1442 p0) hFirst hN hInit hp0

#print axioms generic_even_actual_tail1442
end
end RectangularH3.EvenDivisor
