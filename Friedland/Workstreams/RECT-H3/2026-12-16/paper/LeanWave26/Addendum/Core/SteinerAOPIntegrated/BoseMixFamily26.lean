import BoseMix26
import SteinerPerfectObstruction26

namespace RectangularH3.ShortPencil.Steiner.Bose

/-- An unbounded family in the long third-axis zone where neither the
homogeneous combined Steiner gate nor any even-axis pencil can work.
The mixed proof uses exactly one two-plane and all remaining three-planes. -/
theorem perfect_mixed_family {n k : ℕ} (hn : 0<n) (hk : n+1≤k) :
    let a := 6*n+3
    let b := a+6*k
    let c := a+12*k+2
    Strict a b c ∧ L a b+5≤c ∧
      (L a b+c)*expected a b c=a*b*c ∧
      ¬ AllSteinerCertified a b c ∧ ¬ Wide.Certified a b c ∧
      MixedPlaneCertified a b c ∧ GridSpan a b c (expected a b c) := by
  intro a b c
  let d := 2*n+1
  let r := d*c
  have he : a=3*d := by dsimp [a,d]; omega
  have hB : b=a+6*k := rfl
  have hC : c=a+12*k+2 := rfl
  have ha : 9≤a := by dsimp [a]; omega
  have hab : a≤b := by omega
  have hbc : b<c := by omega
  have hL : L a b+c=3*b := by unfold L; omega
  have hR : (L a b+c)*r=a*b*c := by rw [hL,he]; dsimp [r]; ring
  have hExpected : expected a b c=r := by
    have hd : a+b+c-2=L a b+c := by unfold L; omega
    have hpos : 0<r := Nat.mul_pos (by dsimp [d]; omega) (by omega)
    unfold expected
    rw [hd]
    refine (ceil_eq_iff (by omega : 0<L a b+c) hpos).2 ⟨?_,hR.ge⟩
    rw [←hR]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hS : Strict a b c := by
    refine ⟨by omega,hab,hbc,?_⟩
    unfold Upper
    have H : 3*(b-1)≤(a-1)*(b-1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlong : L a b+5≤c := by unfold L; dsimp [a]; omega
  have hDenB : L a c+b=L a b+c := by unfold L; omega
  have hDenA : L b c+a=L a b+c := by unfold L; omega
  have htarg : 3*r=a*c := by dsimp [r]; rw [he]; ring
  have hfail : ¬AllSteinerCertified a b c := by
    unfold AllSteinerCertified
    rw [hExpected]
    rintro (h|h|h)
    · obtain ⟨_,_,_,_,hm⟩ := necessary_perfect_head (by unfold L; omega) hR h
      dsimp [a] at hC
      omega
    · have e : (L a c+b)*r=a*c*b := by rw [hDenB,hR]; ring
      obtain ⟨t,ht,_,hm,_⟩ := necessary_perfect_head (by unfold L; omega) e h
      have hlt := Nat.mul_lt_mul_of_pos_left hbc (show 0<a by omega)
      have hle := Nat.mul_le_mul_right b ht
      rw [Nat.mul_comm b t,htarg] at hm
      omega
    · have e : (L b c+a)*r=b*c*a := by rw [hDenA,hR]; ring
      obtain ⟨t,ht,_,hm,_⟩ := necessary_perfect_head (by unfold L; omega) e h
      have hlt := Nat.mul_lt_mul_of_pos_right hbc (show 0<a by omega)
      have hle := Nat.mul_le_mul_right a ht
      rw [Nat.mul_comm b a,Nat.mul_comm c a] at hlt
      rw [Nat.mul_comm a t,htarg] at hm
      rw [Nat.mul_comm b a] at hle
      omega
  have hWide : ¬ Wide.Certified a b c := by
    unfold Wide.Certified Wide.Gate
    dsimp [a] at hB hC
    omega
  have hPair : a*b=r+d*L a b := by
    calc
      _ = (3*d)*b := by rw [he]
      _ = d*(3*b) := by ring
      _ = d*(L a b+c) := by rw [hL]
      _ = _ := by dsimp [r]; ring
  have hMix : MixedPlaneCertified a b c := by
    unfold MixedPlaneCertified
    rw [hExpected]
    refine .inl ⟨hab,1,d+4*k,2*d,n,by dsimp [a,d]; omega,by dsimp [d]; omega,by omega,he.ge,?_,?_,?_⟩
    · change 1*(2*d)+(d+4*k)*(3*d)≤d*c
      -- After expansion the mark count is exact.
      have e : c=3*(d+4*k)+2 := by dsimp [a,d]; omega
      rw [e]
      exact le_of_eq (by ring)
    · exact le_of_eq (by rw [hPair]; ring)
    · change 3*(a*b)≤3*r+(3*d)*L a b
      exact le_of_eq (by rw [hPair]; ring)
  exact ⟨hS,hlong,by rwa [hExpected],hfail,hWide,hMix,mixed_plane_certified_grid hMix⟩

#print axioms perfect_mixed_family
end RectangularH3.ShortPencil.Steiner.Bose
