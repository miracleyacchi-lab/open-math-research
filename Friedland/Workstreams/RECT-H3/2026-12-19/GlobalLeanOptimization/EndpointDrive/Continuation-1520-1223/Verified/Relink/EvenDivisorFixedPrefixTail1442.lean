import EvenDivisorPrefixAdvance1442
import EvenDivisorTailDrop1442
import EvenDivisorTailJoin1442
import Mathlib.Algebra.CharZero.Infinite
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact
open scoped BigOperators Matrix
noncomputable section

/-- Exact consumption of the ordinary-tail argument after the marked
receiver space D has been constructed. The actual geometric guard is
a principal open in the remaining points; the prefix rank guard is
intersected with it after D is fixed, not before. -/
theorem ordinary_tail_fixed_prefix1442 {m N l B k:ℕ} (hk:0<k)
    (D:Submodule ℂ (Form1442 l k))
    (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (hP:Function.Surjective P) (hPQ:∀ c:ℂ,Function.Surjective (Q-c • P))
    (z0:Fin m→Fin l→ℂ) (y0:Fin m→Fin B→ℂ)
    (hFirst:∀ (F:D) i,dotProduct (F.val (z0 i)) (P (y0 i))=0 ∧
      dotProduct (F.val (z0 i)) (Q (y0 i))=0)
    (hN:l+(k-1)/2≤m+N) (hInit:Module.finrank ℂ D≤2*N)
    (hGuard:Generic (fun p:NormalRaw1442 N l B→ℂ=>∀ j≤N,
      (∀ T:Finset (Fin (m+j)),T.card=(k+1)/2→∀ θ:Fin k→ℂ,
        (∀ i∈T,dotProduct θ (P (tailJoin1442 y0 (normalRawY1442 p) j i))=0 ∧
          dotProduct θ (Q (tailJoin1442 y0 (normalRawY1442 p) j i))=0)→θ=0) ∧
      (∀ T:Finset (Fin (m+j)),T.card≤l→
        LinearIndependent ℂ (fun i:T=>tailJoin1442 z0 (normalRawZ1442 p) j i.val)))) :
    Generic (fun p:NormalRaw1442 N l B→ℂ=>
      prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) N=⊥) := by
  apply (hGuard.and (generic_prefix_max1442 D P Q)).mono
  intro p hp
  let S (j:ℕ):=prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j
  have h0:S 0=D := by
    ext F
    rw [prefixSolution_mem1442]
    simp
  have hT : ∀ j≤N,∀ (F:S j) i,
      dotProduct (F.val (tailJoin1442 z0 (normalRawZ1442 p) j i)) (P (tailJoin1442 y0 (normalRawY1442 p) j i))=0 ∧
      dotProduct (F.val (tailJoin1442 z0 (normalRawZ1442 p) j i)) (Q (tailJoin1442 y0 (normalRawY1442 p) j i))=0 := by
    intro j hj F i
    have hF:= (prefixSolution_mem1442 D P Q _ _ j F.val).mp F.property
    refine Fin.addCases (m:=m) (n:=j) ?_ ?_ i
    · intro u
      rw [tailJoin_left1442 _ _ _ hj,tailJoin_left1442 _ _ _ hj]
      exact hFirst ⟨F.val,hF.1⟩ u
    · intro u
      rw [tailJoin_right1442 _ _ _ hj,tailJoin_right1442 _ _ _ hj]
      exact hF.2 (Fin.castLE hj u) u.isLt
  exact ordinary_tail_elimination1442 hk P Q hP hPQ S (by simp) _ _ hT
    (fun j hj=>(hp.1 j hj).1) (fun j hj=>(hp.1 j hj).2) hN
    (by rwa [h0]) (prefix_max_advance1442 D P Q p hp.2)

#print axioms ordinary_tail_fixed_prefix1442
end
end RectangularH3.EvenDivisor
