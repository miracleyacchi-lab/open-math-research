import P43VariableZeroScope1015
run_cmd (replayEarlyProofTerms1015 [
  "/workspace/scratch/2ad3bf610b58/h3-early-0933/EvenT5GenericShape0933.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-1015/VariableActiveOne1015.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-1015/VariableActiveTwo1015.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-1015/VariableActiveThree1015.olean"
] ["RectangularH3.Backwards107.variable_active_one_hit_of_rank1015",
   "RectangularH3.Backwards107.variable_active_two_hit_of_rank1015",
   "RectangularH3.Backwards107.variable_active_three_hit_of_rank1015"])

namespace RectangularH3.Backwards107

/-- All residues of the variable actual near-side offset. The exact rank
input may be supplied by the sharper OUTER budget or the generic budget. -/
theorem p43_variable_all_no_scope_of_rank1015 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hm : 4*(a*a)≤m)
    (hRank : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    ¬scopeAfterGeneralFirstExcess1015 a (2*m+p) (2*m+p+a-2+t) := by
  intro h
  let s:=(2*p+t)/4
  have hres : 2*p+t=4*s ∨ 2*p+t=4*s+1 ∨ 2*p+t=4*s+2 ∨ 2*p+t=4*s+3 := by
    dsimp [s]; omega
  have hhit : activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) := by
    rcases hres with h0|h1|h2|h3
    · exact variable_active_zero_hit_of_rank1015 ha hp ht (by omega) h0 hm hRank
    · exact variable_active_one_hit_of_rank1015 ha hp ht ht' h1 hm hRank
    · exact variable_active_two_hit_of_rank1015 ha hp ht ht' h2 hm hRank
    · exact variable_active_three_hit_of_rank1015 ha hp ht ht' h3 hm hRank
  have hp39 : scopeAfterFive8120853 a (2*m+p) (2*m+p+a-2+t) := h.1.1.1.1
  have hp37 : scopeAfterFive10140812 a (2*m+p) (2*m+p+a-2+t) := hp39.1.1
  have hp29 : scopeAfterActiveShift0338 a (2*m+p) (2*m+p+a-2+t) :=
    hp37.1.1.1.1.1.1.1.1
  exact hp29.2.2 hhit

theorem p43_variable_all_no_scope1015 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    ¬scopeAfterGeneralFirstExcess1015 a (2*m+p) (2*m+p+a-2+t) :=
  p43_variable_all_no_scope_of_rank1015 ha hp ht ht' (by omega)
    (variable_active_rank1015 ha hp (by omega) hm)

theorem p43_outer_through_eight_no_scope1015 {a b c : ℕ}
    (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (hc : L a b+6≤c) (hc' : c≤L a b+8) :
    ¬scopeAfterGeneralFirstExcess1015 a b c := by
  let m:=b/2
  let p:=b%2
  let t:=c-L a b
  have hB : b=2*m+p := by dsimp[m,p];omega
  have hP : p≤1 := by dsimp[p];omega
  have hT : 6≤t := by dsimp[t];omega
  have hT' : t≤8 := by dsimp[t];omega
  have hC : c=2*m+p+a-2+t := by dsimp[t];unfold L at *;omega
  rw [hB,hC]
  obtain ⟨hm,hr⟩ := outer_variable_rank1015 (m:=m) ha ha' hP (by omega) hT hT'
  exact p43_variable_all_no_scope_of_rank1015 (by omega) hP hT (by omega) hm hr

#print axioms p43_variable_all_no_scope_of_rank1015
#print axioms p43_variable_all_no_scope1015
#print axioms p43_outer_through_eight_no_scope1015
end RectangularH3.Backwards107
