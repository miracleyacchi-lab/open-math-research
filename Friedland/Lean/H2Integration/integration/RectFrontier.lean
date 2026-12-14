import FullPole
import OpenCheck
namespace ResearchVerification.Friedland.RectH2.FourierPoles
open PartialTangent DenseSupportWitness OrderedPathWitness
set_option maxHeartbeats 1400000

theorem local_chart (a g u d b T q p : ℕ) (ha : 0<a) (hag : a≤g)
    (hu : 0<u) (hpq : p≤q) (hq : q=5*a+2*g) (hb : b=3*a+g)
    (hp : p=4*u+d) (hT : T=3*u+d)
    (hcap : a*d ≤ g*u+p) : Witness b T q p := by
  rcases le_total u d with h|h
  · apply JointWitness.of_slot_data a g u d b T q p hpq hq hb hp hT
    exact slots ha hag hu h (hp ▸ hcap)
  · apply binary_selected_witness a g u d b T q p (.inl ha) hpq hq hb hp hT
    rw [min_eq_right hag,min_eq_right h,Nat.sub_self]
    omega

theorem floor_zero (b c : ℕ) (hb : 5≤b) (hs : b+2≤c) (hc : c<2*(b-1)) :
    let r := expected b c
    7*b≤4*r → r-c < 3*c-2*r → BoundedWitness b c r := by
  intro r ht hy
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  obtain ⟨ha,_,hu,_,_,_,_,_,_,_⟩ := global_path_parameters b c hb hs hc
  change 0<a at ha
  change 0<u at hu
  have h₁ : r=5*a+2*g := by omega
  have h₂ : b=3*a+g := by omega
  have h₃ : r=4*u+d := by omega
  have h₄ : c=3*u+d := by omega
  have hcap : a*d ≤ g*u+r := by
    have he : (5*a+2*g)*(3*u+d)+(4*u+d)*(3*a+g)+a*d =
        3*(3*a+g)*(3*u+d)+g*u := by ring
    rw [← h₁,← h₂,← h₃,← h₄] at he
    have h : 3*b*c ≤ (b+c+1)*r := NarrowStrip.rank_budget b c
    nlinarith only [he,h]
  exact bounded_of_complex (full_owner_witness b c r
    (local_chart a g u d b c r r ha (by omega) hu le_rfl h₁ h₂ h₃ h₄ hcap))

/-- The closed upper region, in the original variables and on the original grid. -/
theorem upper (b c : ℕ) (hb : 5≤b) (hs : b<c) (hc : c<2*(b-1))
    (ht : 7*b≤4*expected b c) : BoundedWitness b c (expected b c) := by
  by_cases he : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  let r := expected b c
  obtain ⟨_,_,_,hj,_,_,_,_,_,_⟩ := global_path_parameters b c hb (by omega) hc
  by_cases hy : r-c<3*c-2*r
  · exact floor_zero b c hb (by omega) hc ht hy
  · apply BinaryDetector.all_unequal b c hb (by omega) hc
    change (2*b-r)/(2*r-3*b) ≠ (r-c)/(3*c-2*r)
    change 0<3*c-2*r at hj
    rw [Nat.div_eq_of_lt (show 2*b-r<2*r-3*b by omega)]
    exact ne_of_lt ((Nat.div_pos (by omega) hj))

theorem upper_by_shape (b c : ℕ) (hb : 5≤b) (hs : b<c) (hc : c<2*(b-1))
    (hshape : 7*(b+1) ≤ 5*c) : BoundedWitness b c (expected b c) := by
  apply upper b c hb hs hc
  apply le_of_mul_le_mul_left _ (show 0 < b+c+1 by omega)
  nlinarith only [NarrowStrip.rank_budget b c,Nat.mul_le_mul_left b hshape]
#print axioms local_chart
#print axioms floor_zero
#print axioms upper
#print axioms upper_by_shape
end ResearchVerification.Friedland.RectH2.FourierPoles
