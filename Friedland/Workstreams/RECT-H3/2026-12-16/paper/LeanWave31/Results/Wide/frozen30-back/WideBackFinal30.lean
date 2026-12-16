import WideFinal29
import WideBackRoster30

/-! Exact dual-density coverage, without any post-diagonal or deficit condition. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare

variable {a b c q p v n R : ℕ}

/-- Reorienting the construction needs only the volume inequality.
There is no assumption that the last two axes are in sorted order. -/
theorem direct_ratio (ha : 2≤a) (hb : 0<b) (hq : 0<q) (hp : p<q*a)
    (hP : NatRealized a q q 0 0 (q*a-p) p)
    (data : Record a q p v) (hv : v≤b) (he : b=q*n) (hr : R=p*n)
    (hc : a*b*c ≤ (a+b+c-2)*R) : GridSpan a b c R := by
  subst b R
  have hn : 0<n := by
    by_contra! h
    rw [show n=0 by omega,Nat.mul_zero] at hb
    omega
  rw [show a+q*n+c-2=a+q*n-2+c by omega] at hc
  have hu := upper_ratio (D:=q*a-p) hn (by omega) hc
  have htop : c≤p*(a+q*n-2)/(q*a-p) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  exact grid_of_complex (span_project_last htop (complex_of_grid (grid_of_realized
    (chart ha hq hp hP data hv))))

theorem first_ratio_bounds (h : Strict a b c) :
    c < expected a b c ∧ 2*expected a b c < a*c := by
  have ha := h.first
  have hb := h.ordered₁
  have hc := h.ordered₂
  obtain ⟨hcr,_,_,hu⟩ := ceiling_bounds h
  refine ⟨hcr,?_⟩
  let D := a+b+c-2
  have h₁ : 2*b+3≤D := by unfold D; omega
  have h₂ : D≤3*c := by unfold D; omega
  apply Nat.lt_of_mul_lt_mul_left (a:=D)
  calc
    _ = 2*(D*expected a b c) := by ring
    _ < 2*(a*b*c+D) := Nat.mul_lt_mul_of_pos_left hu (by decide)
    _ = 2*(a*b*c)+2*D := Nat.mul_add ..
    _ ≤ 2*(a*b*c)+3*(a*c) := Nat.add_le_add_left (by
      have := Nat.mul_le_mul_right c ha; omega) _
    _ = (2*b+3)*(a*c) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₁

theorem integral_third (h : Strict a b c) (he : c ∣ expected a b c) :
    GridSpan a b c (expected a b c) := by
  have hab := h.ordered₁
  have ha := h.first
  have hb := h.ordered₂
  obtain ⟨t,ht⟩ := he
  have hc := (first_ratio_bounds h).2
  rw [ht,show 2*(c*t)=(2*t)*c by ring] at hc
  have ht' := Nat.lt_of_mul_lt_mul_right hc
  apply Boundary.Matching.grid_of_matching_budget ht'.le (ht'.le.trans hab)
    (by omega) (by omega) ht.ge
  apply Nat.le_of_mul_le_mul_right _ (show 0<c by omega)
  calc
    _ ≤ _ := (ceiling_bounds h).2.2.1
    _ = (expected a b c+t*L a b)*c := by
      rw [ht,show a+b+c-2=L a b+c by unfold L; omega]; ring

theorem back_density (h : Strict a b c) (ha : 13≤a) (ha' : a≤24) (hb : 65≤b)
    (hq : q=2 ∨ q=3) (he : c ∣ q*expected a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := he
  rw [Nat.mul_comm c p] at he
  have hq' : 0<q := by omega
  have hc := h.ordered₂
  obtain ⟨hl,hu⟩ := first_ratio_bounds h
  have hp : q<p := by
    have := Nat.mul_lt_mul_of_pos_left hl hq'
    rw [he] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have hp' : 2*p<q*a := by
    have := Nat.mul_lt_mul_of_pos_left hu hq'
    rw [Nat.mul_left_comm q 2,he,← Nat.mul_assoc,← Nat.mul_assoc] at this
    exact Nat.lt_of_mul_lt_mul_right this
  by_cases hm : p%q=0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hm
    apply integral_third h
    refine ⟨k, Nat.eq_of_mul_eq_mul_left hq' ?_⟩
    rw [he,hk]; ring
  have hvol := (ceiling_bounds h).2.2.1
  have hv : start30 q p≤c := by
    unfold start30
    split
    · rename_i cond
      have H : 3*(a*b) ≤ 5*(a+b+c-2) := by
        apply Nat.le_of_mul_le_mul_right _ (show 0<c by omega)
        calc
          _ = q*(a*b*c) := by rw [cond.1]; ring
          _ ≤ q*((a+b+c-2)*expected a b c) := Nat.mul_le_mul_left _ hvol
          _ = p*(a+b+c-2)*c := by rw [Nat.mul_left_comm,he]; ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cond.2)
      have := Nat.mul_le_mul_right b ha
      omega
    · omega
  rw [Nat.mul_right_comm a b c, show a+b+c-2=a+c+b-2 by omega] at hvol
  have rows : Records (backRows q) := by
    rcases hq with rfl|rfl
    · exact backTwos
    · exact backThrees
  have data := backHit rows ha ha' hp hp'.le hm
  have hpure : NatRealized a q q 0 0 (q*a-p) p := by
    rcases hq with rfl|rfl
    · exact pure_two (by omega) (by omega) (by omega) (by omega)
    · exact pure_three (by omega) (by omega) (by omega) hm
  have hc' : c%q=0 := by
    have hmc : p*c%q=0 := by rw [←he,Nat.mul_mod_right]
    rw [Nat.mul_mod p c q] at hmc
    rcases hq with rfl|rfl
    · rw [show p%2=1 by omega] at hmc; omega
    · rcases (show p%3=1 ∨ p%3=2 by omega) with r|r <;> rw [r] at hmc <;> omega
  obtain ⟨n,hn⟩ := Nat.dvd_of_mod_eq_zero hc'
  have hr : expected a b c=p*n := by
    apply Nat.eq_of_mul_eq_mul_left hq'
    rw [he,Nat.mul_left_comm q p,← hn]
  exact Boundary.Matching.swap_last (direct_ratio (by omega) (by omega) hq'
    (by omega) hpure data hv hn hr hvol)

/-- Every third-axis density of denominator ≤3, at every strict third
axis and every width at least 65 in the 13–24 band. -/
theorem wide_third_denominator (h : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hb : 65≤b) (hr : c ∣ 2*expected a b c ∨ c ∣ 3*expected a b c) :
    SpanAt a b c := by
  apply complex_of_grid
  rcases hr with h₂|h₃
  · exact back_density h ha ha' hb (.inl rfl) h₂
  · exact back_density h ha ha' hb (.inr rfl) h₃

#print axioms direct_ratio
#print axioms first_ratio_bounds
#print axioms integral_third
#print axioms back_density
#print axioms wide_third_denominator
end RectangularH3.Wide29
