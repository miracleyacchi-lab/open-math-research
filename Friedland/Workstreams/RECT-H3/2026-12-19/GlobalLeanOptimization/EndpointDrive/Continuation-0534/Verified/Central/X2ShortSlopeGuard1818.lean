import X2OrderedRectangularLift0945

namespace RectangularH3.X2
open MvPolynomial

variable {K G : Type*} [Field K] [Fintype G]
variable {F : G → Type*} [∀ g,Fintype (F g)] [∀g,DecidableEq (F g)] [DecidableEq K]

/-- One fixed native slope guard for all owners in (54). Pairs already
distinct at η=0 give their actual affine difference. Collision pairs
have the known factor η removed, so the common product stays nonzero
at η=0. At the common restored nonzero η all owner slopes really are
injective on their original marked labels. -/
theorem short_all_slope_guard1818
    (s₀ s₁ : ∀ g, F g → K)
    (hSep : ∀ g (i j : F g),i≠j → s₀ g i=s₀ g j → s₁ g i≠s₁ g j) :
    let q (g : G) (i j : F g) : MvPolynomial (Fin 3) K :=
      if s₀ g i = s₀ g j then C (s₁ g i-s₁ g j) else
        C (s₀ g i-s₀ g j) + X 0 * C (s₁ g i-s₁ g j)
    let d := ∏ g, ∏ i, ∏ j ∈ Finset.univ.erase i, q g i j
    eval 0 d ≠ 0 ∧
      ∀ (t : Fin 3→K), t 0 ≠ 0 → eval t d ≠ 0 →
        ∀ g, Function.Injective (fun h : F g => s₀ g h + t 0 * s₁ g h) := by
  intro q d
  have he (t : Fin 3→K) :
      eval t d = ∏ g, ∏ i, ∏ j ∈ Finset.univ.erase i, eval t (q g i j) := by
    simp only [d,map_prod]
  refine ⟨?_,?_⟩
  · rw [he]
    refine Finset.prod_ne_zero_iff.mpr fun g _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hn : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    by_cases hs : s₀ g i=s₀ g j
    · simpa only [q,if_pos hs,eval_C] using sub_ne_zero.mpr (hSep g i j hn hs)
    · simpa only [q,if_neg hs,map_add,map_mul,eval_C,eval_X,Pi.zero_apply,zero_mul,add_zero]
        using sub_ne_zero.mpr hs
  · intro t hη hd g i j hij
    by_contra hn
    rw [he] at hd
    have hg := Finset.prod_ne_zero_iff.mp hd g (Finset.mem_univ _)
    have hi := Finset.prod_ne_zero_iff.mp hg i (Finset.mem_univ _)
    have hj := Finset.prod_ne_zero_iff.mp hi j (Finset.mem_erase.mpr ⟨Ne.symm hn,Finset.mem_univ _⟩)
    by_cases hs : s₀ g i=s₀ g j
    · change s₀ g i + t 0*s₁ g i = s₀ g j + t 0*s₁ g j at hij
      rw [hs] at hij
      have ht : s₁ g i = s₁ g j := mul_left_cancel₀ hη (add_left_cancel hij)
      exact hSep g i j hn hs ht
    · apply hj
      simp only [q,if_neg hs,map_add,map_mul,eval_C,eval_X]
      calc
        _ = (s₀ g i + t 0 * s₁ g i) - (s₀ g j + t 0 * s₁ g j) := by ring
        _ = 0 := sub_eq_zero.mpr hij

#print axioms short_all_slope_guard1818
end RectangularH3.X2
