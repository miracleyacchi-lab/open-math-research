import RectOpen
namespace ResearchVerification.Friedland.RectH2.GapBound
open OrderedPathWitness BinaryDetector DirectCapacity SelectedPole

theorem product_bound (b s r k J : ℕ) (hk : 0 < k)
    (h : k+J=3*s) (hr : 2*r=3*b+k) (hsize : 3*s*(s-1) ≤ 2*b) :
    (k-1)*J ≤ r := by
  have h₁ : (J:ℤ)=3*(s:ℤ)-k := by omega
  have h₂ : (2:ℤ)*r=3*(b:ℤ)+k := by omega
  have h₃ : (3:ℤ)*s*((s:ℤ)-1) ≤ 2*(b:ℤ) := by
    have h' : (3:ℤ)*s*((s-1:ℕ):ℤ) ≤ 2*(b:ℤ) := by exact_mod_cast hsize
    rw [show ((s-1:ℕ):ℤ)=(s:ℤ)-1 by omega] at h'
    exact h'
  let x : ℤ := 2*(k:ℤ)-3*s
  have h₄ : 0 ≤ x*(x-1) := by
    by_cases hx : 0 < x
    · exact mul_nonneg hx.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have he : (4:ℤ)*((k:ℤ)-1)*J - 4*r =
      3*(3*(s:ℤ)*(s-1)-2*b)-x*(x-1) := by
    rw [h₁]
    dsimp only [x]
    linarith only [h₂]
  have h₅ : ((k:ℤ)-1)*J ≤ (r:ℤ) := by linarith only [he,h₃,h₄]
  rw [← show ((k-1:ℕ):ℤ)=(k:ℤ)-1 by omega] at h₅
  exact_mod_cast h₅

theorem capacity (b c : ℕ) (hb : 5 ≤ b) (hs : b+2 ≤ c) (hc : c<2*(b-1))
    (h : (2*b-expected b c)%(2*expected b c-3*b) *
      (3*c-2*expected b c-(expected b c-c)%(3*c-2*expected b c)) ≤ expected b c) :
    BoundedWitness b c (expected b c) := by
  by_cases he : (2*b-expected b c)/(2*expected b c-3*b) =
      (expected b c-c)/(3*c-2*expected b c)
  · exact equal_capacity b c hb hs hc he h
  · exact all_unequal b c hb hs hc he

theorem near (b c : ℕ) (hb : 5 ≤ b) (hs : b < c) (hc : c<2*(b-1))
    (hsize : 3*(c-b)*(c-b-1) ≤ 2*b) : BoundedWitness b c (expected b c) := by
  by_cases ha : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  have hd : b+2 ≤ c := by omega
  obtain ⟨hu,hk,hR,hJ,hq,hb',hp,hc',_⟩ := global_path_parameters b c hb hd hc
  apply capacity b c hb hd hc
  refine le_trans (Nat.mul_le_mul ?_ (Nat.sub_le _ _)) (product_bound b (c-b) (expected b c)
    (2*expected b c-3*b) (3*c-2*expected b c) hk (by omega) (by omega) hsize)
  have h := Nat.mod_lt (2*b-expected b c) hk
  omega

theorem last (b : ℕ) (hb : 5 ≤ b) :
    BoundedWitness b (2*b-3) (expected b (2*b-3)) := by
  let c := 2*b-3
  let r := expected b c
  have hs : b+2 ≤ c := by unfold c;omega
  have hc : c<2*(b-1) := by unfold c;omega
  obtain ⟨hu,hk,hR,hJ,hq,hb',hp,hc',_⟩ := global_path_parameters b c hb hs hc
  have hrr : 3*b*c ≤ (b+c+1)*r := NarrowStrip.rank_budget b c
  have he : 2*b-2<r := by
    by_contra! he
    have bad := hrr.trans (Nat.mul_le_mul_left _ he)
    have hz : (3:ℤ)*b*c ≤ ((b:ℤ)+c+1)*((2*b-2:ℕ):ℤ) := by exact_mod_cast bad
    rw [show (c:ℤ)=2*b-3 by unfold c;omega,show ((2*b-2:ℕ):ℤ)=2*b-2 by omega] at hz
    linarith
  apply capacity b c hb hs hc
  change 2*b-2<expected b c at he
  have hle : (2*b-expected b c)%(2*expected b c-3*b) ≤ 1 :=
    (Nat.mod_le _ _).trans (by omega)
  exact (Nat.mul_le_mul_right _ hle).trans (by rw [one_mul];omega)

end ResearchVerification.Friedland.RectH2.GapBound
