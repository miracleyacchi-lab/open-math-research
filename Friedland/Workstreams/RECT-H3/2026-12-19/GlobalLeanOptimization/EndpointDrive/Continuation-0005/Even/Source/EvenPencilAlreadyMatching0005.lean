import MatchingCases
import Mathlib.Tactic.Ring

namespace RectangularH3.Boundary.Matching

/-- When both kinds of blocks use an even matching pair, the smaller
per-plane owner budget can instead be used on every plane. -/
theorem uniform_of_even_pairs_and_remainder_0005 {a b n s r w u : ℕ}
    (hc : 0 < 2*n+s) (ha : 2*w ≤ a) (hb : 2*w ≤ b)
    (hslots : n*(2*w)+s*u ≤ r) (hp : a*b ≤ r+w*L a b)
    (hu : a*b ≤ r+u*L a b) : Gate a b (2*n+s) r := by
  apply (gate_iff_exists hc).mpr
  let m := min w u
  have hw : m ≤ w := min_le_left _ _
  have huv : m ≤ u := min_le_right _ _
  have hfit : (2*n+s)*m ≤ r := calc
    (2*n+s)*m = n*(2*m)+s*m := by ring
    _ ≤ n*(2*w)+s*u := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
      (Nat.mul_le_mul_left _ huv)
    _ ≤ r := hslots
  refine ⟨m,by omega,by omega,hfit,?_⟩
  rcases le_total w u with h|h
  · simpa [m,min_eq_left h] using hp
  · simpa [m,min_eq_right h] using hu

theorem one_plane_cost_is_matching_budget_0005 {a b r u : ℕ}
    (ha : u ≤ a) (hb : u ≤ b) (hr : u ≤ r) (hL : 2≤a+b)
    (h : (a-u)*(b-u) ≤ r-u) : a*b ≤ r+u*L a b := by
  have ha' : u+(a-u)=a := by omega
  have hb' : u+(b-u)=b := by omega
  have hL' : L a b+2=a+b := by unfold L; omega
  have he : (a-u)*(b-u)+u*(a+b)=a*b+u*u := by
    calc
      (a-u)*(b-u)+u*(a+b) = (a-u)*(b-u)+u*((u+(a-u))+(u+(b-u))) := by
        rw [ha',hb']
      _ = (u+(a-u))*(u+(b-u))+u*u := by ring
      _ = _ := by rw [ha',hb']
  have hge : u ≤ u*u := by
    by_cases hz : u=0
    · simp [hz]
    · simpa using Nat.mul_le_mul_left u (show 1≤u from by omega)
  have hmul : u*(a+b)=u*L a b+2*u := by rw [←hL']; ring
  omega

/-- This is the even-t portion of the V22 V.10 pair + optional singleton
test. It is not a new geometric obligation on top of Matching. -/
def EvenPairOneTest0005 (a b c r : ℕ) : Prop :=
  a ≤ b ∧ 2 ≤ c ∧ ∃ t u : ℕ, 2 ≤ t ∧ t%2=0 ∧ t ≤ a ∧
    (c/2)*t+u ≤ r ∧ 2*(a*b) ≤ 2*r+t*L a b ∧
    (c%2=0 ∨ u≤a ∧ (a-u)*(b-u)≤r-u)

theorem even_pair_one_test_implies_matching_0005 {a b c r : ℕ}
    (h : EvenPairOneTest0005 a b c r) : Gate a b c r := by
  rcases h with ⟨hab,hc,t,u,_,he,hta,hm,hp,hu⟩
  let w := t/2
  have ht : 2*w=t := by dsimp [w]; omega
  have hw : 2*w≤a := by omega
  have ha : 2*w≤b := by omega
  have hp' : a*b ≤ r+w*L a b := by
    have htL : t*L a b=2*(w*L a b) := by rw [← ht, Nat.mul_assoc]
    omega
  by_cases hpar : c%2=0
  · have hce : c=2*(c/2) := by omega
    have hfit : c*w=(c/2)*t := by calc
      c*w = (c/2)*(2*w) := by
        conv_lhs => rw [hce]
        ring
      _ = _ := by rw [ht]
    exact (gate_iff_exists (by omega)).mpr ⟨w,hw,ha,by omega,hp'⟩
  have hu' := hu.resolve_left hpar
  have huB := hu'.1.trans hab
  have huR : u≤r := by omega
  have huL : 2≤a+b := by omega
  have hcc : 2*(c/2)+1=c := by omega
  have hs : (c/2)*(2*w)+1*u≤r := by simpa [ht] using hm
  simpa only [hcc] using uniform_of_even_pairs_and_remainder_0005
    (n:=c/2) (s:=1) (by omega) hw ha hs hp'
    (one_plane_cost_is_matching_budget_0005 hu'.1 huB huR huL hu'.2)

#print axioms uniform_of_even_pairs_and_remainder_0005
#print axioms one_plane_cost_is_matching_budget_0005
#print axioms even_pair_one_test_implies_matching_0005
end RectangularH3.Boundary.Matching
