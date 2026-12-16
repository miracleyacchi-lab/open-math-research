import SteinerUnpadded27
import SkolemBreakArith27
import OddTailGate21

namespace RectangularH3.ShortPencil.Steiner.Break

theorem no_alternate {x y z r : ℕ}
    (h : 2*r+x*L x y<2*(x*y) ∧ 3*r+x*L x y<3*(x*y)) :
    ¬ AllSteinerGate x y z r ∧ ¬ Bose.MixedPlaneGate x y z r ∧
      ¬ Wide.OddGate x y z r := by
  refine ⟨?_,?_,?_⟩
  · intro hg
    obtain ⟨q,_,hx,_,_,hcost⟩ := all_steiner_gate_iff.mp hg
    have := Nat.mul_le_mul_right (L x y) hx
    omega
  · rintro ⟨_,_,_,_,_,_,_,_,hx,_,_,hcost⟩
    have := Nat.mul_le_mul_right (L x y) hx
    omega
  · rintro ⟨_,hb⟩
    obtain ⟨_,_,_,_,_,hx,_,hcost,_,_⟩ := Wide.odd_budget_optimal.mp hb
    have := Nat.mul_le_mul_right (L x y) hx
    omega

theorem no_original {a b c r : ℕ} (ha : 7≤a) (ha' : a%6=1)
    (hc : 2*a+5<c) (hc' : c%3≠0) (hl : 4<L a b)
    (he : 3*(a*b)=a*(L a b+c)) (hr : 3*r≤c*a+2) :
    ¬ AllSteinerGate a b c r ∧ ¬ Bose.MixedPlaneGate a b c r ∧
      ¬ Wide.OddGate a b c r := by
  refine ⟨?_,?_,?_⟩
  · intro hg
    obtain ⟨q,_,hx,_,hm,hcost⟩ := all_steiner_gate_iff.mp hg
    have hq := force_whole_head (by omega) hr he hcost
    have hpad := no_padded_whole_head (s:=catalogSlices c) ha
      (by unfold catalogSlices; omega) hr
    have := Nat.mul_le_mul_left (catalogSlices c) hq
    omega
  · rintro ⟨_,_,_,_,_,_,_,_,hx,_,_,hcost⟩
    have := force_whole_head (by omega) hr he hcost
    omega
  · rintro ⟨_,hb⟩
    obtain ⟨_,_,_,_,_,_,_,hcost,howner,_⟩ := Wide.odd_budget_optimal.mp hb
    have := too_many_pairs ha' hc hl hr he hcost
    omega

/-- Genuine strict nonperfect improvement for all a=1 mod 6, b≥2a+1 odd
and c=2b−a+2 not divisible by 3. No bound on a or b. -/
theorem skolem_strict_improvement {a b c : ℕ} (ha : 7≤a) (ha' : a%6=1)
    (hb : 2*a+1≤b) (hb' : b%2=1)
    (hc : c+a=2*b+2) (hc' : c%3≠0) :
    Strict a b c ∧ L a b+5≤c ∧ a*b*c<(L a b+c)*expected a b c ∧
      ¬ AllSteinerCertified a b c ∧ ¬ Bose.MixedPlaneCertified a b c ∧
      ¬ Wide.Certified a b c ∧ ¬ Wide.OddCertified a b c ∧
      MixedOptimalCertified a b c ∧ GridSpan a b c (expected a b c) := by
  let r := expected a b c
  have hL : L a b+c=3*b := by unfold L; omega
  have hE : 3*(a*b)=a*(L a b+c) := by rw [hL]; ring
  have hs : Strict a b c := by
    refine ⟨by omega,by omega,by omega,?_⟩
    unfold Upper
    have := Nat.mul_le_mul_right (b-1) (show 3≤a-1 by omega)
    omega
  have hr : c*a≤3*r ∧ 3*r≤c*a+2 := expected_between_thirds (by omega) hE
  have hlt : c*a<3*r := by
    have hmod : (c*a)%3=c%3 := by
      rw [Nat.mul_mod,show a%3=1 by omega,Nat.mul_one,Nat.mod_mod]
    omega
  have hnonperfect : a*b*c<(L a b+c)*r := by
    rw [hL]
    simpa only [show b*(c*a)=a*b*c by ring,show b*(3*r)=3*b*r by ring] using
      Nat.mul_lt_mul_of_pos_left hlt (show 0<b by omega)
  have hmain := no_original ha ha' (by omega) hc' (by unfold L; omega) hE hr.2
  have hx := no_alternate (z:=b) (y:=c) (x:=a) (r:=r)
    (alternate_cost ha le_rfl (by omega) (by omega) (by unfold L; omega) hr.2)
  have hy := no_alternate (z:=a) (y:=c) (x:=b) (r:=r)
    (alternate_cost ha (by omega) (by omega) (by omega) (by unfold L; omega) hr.2)
  have hg := aligned_grid (by omega : a≤b) (by omega : c≠1)
    (show AdmissibleHead a from ⟨by omega,.inl ha'⟩) ha le_rfl hE
  refine ⟨hs,by unfold L; omega,hnonperfect,?_,?_,?_,?_,hg⟩
  · rintro (h|h|h)
    · exact hmain.1 h
    · exact hx.1 h
    · exact hy.1 h
  · rintro (h|h|h)
    · exact hmain.2.1 h
    · exact hx.2.1 h
    · exact hy.2.1 h
  · unfold Wide.Certified Wide.Gate; omega
  · rintro (h|h|h)
    · exact hmain.2.2 h
    · exact hx.2.2 h
    · exact hy.2.2 h

/-- A two-parameter subfamily, including arbitrarily large first axes. -/
theorem skolem_witness_family {n k : ℕ} (hn : 0<n) (hk : n≤k) :
    let a := 6*n+1
    let b := a+6*k+2
    let c := a+12*k+6
    Strict a b c ∧ L a b+5≤c ∧ a*b*c<(L a b+c)*expected a b c ∧
      ¬ AllSteinerCertified a b c ∧ ¬ Bose.MixedPlaneCertified a b c ∧
      ¬ Wide.Certified a b c ∧ ¬ Wide.OddCertified a b c ∧
      MixedOptimalCertified a b c ∧ GridSpan a b c (expected a b c) := by
  intro a b c
  apply skolem_strict_improvement <;> dsimp [a,b,c] <;> omega

#print axioms skolem_strict_improvement
#print axioms skolem_witness_family
end RectangularH3.ShortPencil.Steiner.Break
