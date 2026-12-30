import FAV24UniformLocalMain2039
import FAV24UniformLocalTail2039

open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- The actual local slopes strictly decrease through each packet:
main positions, the crossover, and tail positions. This proves the
denominator separation condition without scanning any finite formats. -/
theorem localBeta_strictAnti2039 (N P q k : ℕ) (hN : 0<N) (hP : 0<P)
    {i j : ℕ} (hij : i<j) (hj : j<k+q) :
    localBeta2039 N P q k j<localBeta2039 N P q k i := by
  by_cases hi:i<k
  · by_cases hjk:j<k
    · simp only [localBeta2039,if_pos hi,if_pos hjk]
      exact (mainOrder2039 N P q k (i+1) (j+1) (by omega) (by omega)).2
    · simp only [localBeta2039,if_pos hi,if_neg hjk]
      exact (mixedOrder2039 N P q k (i+1) (j-k+1) hN hP (by omega) (by omega)).2
  · have hjk : ¬j<k := by omega
    simp only [localBeta2039,if_neg hi,if_neg hjk]
    exact (tailOrder2039 N P q (i-k+1) (j-k+1) hN hP (by omega) (by omega)).2

theorem localBeta_inj2039 (N P q k : ℕ) (hN : 0<N) (hP : 0<P)
    {i j : ℕ} (hi : i<k+q) (hj : j<k+q) (ne : i≠j) :
    localBeta2039 N P q k i≠localBeta2039 N P q k j := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact Ne.symm (ne_of_lt (localBeta_strictAnti2039 N P q k hN hP h hj))
  · exact ne_of_lt (localBeta_strictAnti2039 N P q k hN hP h hi)

/-- The two rate scales also separate all actual velocities within a
packet. Main and terminal orders are opposite across the crossover. -/
theorem localAlpha_inj2039 (N P q k : ℕ) (hN : 0<N) (hP : 0<P)
    {i j : ℕ} (hi : i<k+q) (hj : j<k+q) (ne : i≠j) :
    localAlpha2039 N q k i≠localAlpha2039 N q k j := by
  have dir {x y : ℕ} (hxy : x<y) (hy : y<k+q) :
      localAlpha2039 N q k x≠localAlpha2039 N q k y := by
    by_cases hx:x<k
    · by_cases hyk:y<k
      · simp only [localAlpha2039,if_pos hx,if_pos hyk]
        exact ne_of_lt (mainOrder2039 N P q k (x+1) (y+1) (by omega) (by omega)).1
      · simp only [localAlpha2039,if_pos hx,if_neg hyk]
        exact Ne.symm (ne_of_lt (mixedOrder2039 N P q k (x+1) (y-k+1) hN hP
          (by omega) (by omega)).1)
    · have hyk : ¬y<k := by omega
      simp only [localAlpha2039,if_neg hx,if_neg hyk]
      exact ne_of_lt (tailOrder2039 N P q (x-k+1) (y-k+1) hN hP
        (by omega) (by omega)).1
  rcases lt_or_gt_of_ne ne with h|h
  · exact dir h hj
  · exact Ne.symm (dir h hi)

/-- Choose one actual group scale that kills every cross-group term
even after the different normalizations of all physical columns. -/
theorem chooseCommonScale2039 {P : Type*} [Fintype P] (A : P→ℕ) :
    ∃ G : ℕ,0<G ∧ ∀p,A p<G := by
  classical
  refine ⟨1+∑p,A p,by omega,?_⟩
  intro p
  have h : A p≤∑q,A q := Finset.single_le_sum (fun q _=>Nat.zero_le (A q)) (Finset.mem_univ p)
  omega

/-- Injective packet centers are provided for any finite physical
packet partition; no numerical choice remains as an extra premise. -/
theorem choosePacketCenters2039 (H : Type*) [Fintype H] :
    ∃ center : H → ℂ,Function.Injective center := by
  classical
  let e := Fintype.equivFin H
  refine ⟨fun g=>(e g).val,?_⟩
  intro g h eq
  apply e.injective
  apply Fin.ext
  change ((e g).val:ℂ)=((e h).val:ℂ) at eq
  exact_mod_cast eq

#print axioms localBeta_strictAnti2039
#print axioms localBeta_inj2039
#print axioms localAlpha_inj2039
#print axioms chooseCommonScale2039
#print axioms choosePacketCenters2039
end
end RectangularH3.FA2039S
