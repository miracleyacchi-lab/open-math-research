import WideMatrixTail30
import WideBackFinal30

/-! Rational densities with slack, including nondivisible widths and
nonintegral label residuals. The extra matrix columns pay for their own
marked labels, which are counted in the same global R. -/
namespace RectangularH3.Wide29
open Split26

variable {a b c q p D v t n d w k s y R : ℕ}

theorem adjusted_budget (ha : 2≤a)
    (hw : p*(a+q*t-2)+q*y < D*w+q)
    (h : D*(w+q*k) ≤ p*(a-2)+q*R) :
    p*t + (y+D*k) ≤ R := by
  rw [show p*(a+q*t-2)=p*(a-2)+q*(p*t) by
    rw [show a+q*t-2=a-2+q*t by omega]; ring] at hw
  rw [show D*(w+q*k)=D*w+q*(D*k) by ring] at h
  by_contra! hn
  have hq := Nat.mul_le_mul_left q (show R+1 ≤ p*t+(y+D*k) by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_add] at hq
  omega

def cap (a q p R : ℕ) := (p*(a-2)+q*R)/(q*a-p)

theorem cap_cost (ha : 2≤a)
    (hv : v≤q*n) (hr : p*n≤R) :
    p*(a+v-2) ≤ p*(a-2)+q*R := by
  calc
    _ ≤ p*(a+q*n-2) := Nat.mul_le_mul_left _ (by omega)
    _ = p*(a-2)+q*(p*n) := by rw [show a+q*n-2=a-2+q*n by omega]; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _

theorem shifted_seed (ha : 2≤a) (hq : 0<q) (hp : p<q*a)
    (hP : NatRealized a q q 0 0 (q*a-p) p)
    (hs : SeedList a q p v t) (hv : v≤q*n) (hr : p*n≤R) :
    Block a (cap a q p R) q p R t := by
  let C := cap a q p R
  have hD : 0<q*a-p := by omega
  obtain ⟨w,y,he,hu,hy,r⟩ := hs (C%q) (Nat.mod_lt _ hq)
  have hw : w≤C := (Nat.le_div_iff_mul_le hD).mpr (by
    rw [Nat.mul_comm]
    exact hu.trans (cap_cost ha hv hr))
  obtain ⟨k,hk⟩ := same_residue hw he
  have hd : (q*a-p)*(w+q*k) ≤ p*(a-2)+q*R := by
    rw [←hk]
    exact Nat.mul_div_le _ _
  have H := adjusted_budget ha hy hd
  change NatRealized a (q*t) C (p*t) 0 (R-p*t) 0
  rw [hk]
  exact moreY (extendC hP (route_sound small_realized r) k) (by omega)

/-- A broad block may leave arbitrary nonnegative room in R, even
when qR is not a multiple of the chosen width. -/
theorem shifted_block (ha : 2≤a) (hq : 0<q) (hp : p<q*a)
    (hP : NatRealized a q q 0 0 (q*a-p) p)
    (data : Record a q p v) (hv : v≤q*n) (hr : p*n≤R) :
    Piece a (q*n) (cap a q p R) R (p*n) := by
  obtain ⟨m,hm,hb,hs,ht⟩ := data
  have hn : m*(m-1)≤n := Nat.le_of_mul_le_mul_left (hb.trans hv) hq
  obtain ⟨i,j,he⟩ := coin hm hn
  have he' : p*(m*i+(m+1)*j) ≤ R := by rwa [←he]
  have hl : p*(m*i) ≤ R := by rw [Nat.mul_add p (m*i)] at he'; omega
  have hh : p*((m+1)*j) ≤ R := by rw [Nat.mul_add p (m*i)] at he'; omega
  have h := block_add (block_repeat (shifted_seed ha hq hp hP hs hv hr) i hl)
    (block_repeat (shifted_seed ha hq hp hP ht hv hr) j hh) he'
  rw [←he] at h
  exact h

/-- The complete shifted construction, with d single-column summands.
No equal-ratio, congruence, or perfect budget is required. -/
theorem shifted_grid (ha : 2≤a) (hq : 0<q) (hp : p<q*a)
    (hP : NatRealized a q q 0 0 (q*a-p) p)
    (data : Record a q p v) (hv : v≤q*n) (hb : b=q*n+d)
    (hs : s≤a) (hr : p*n+s*d≤R)
    (hC : (q*a-p)*c ≤ p*(a-2)+q*R)
    (ht : d=0 ∨ s+(a-s)*(cap a q p R-s)≤R) :
    GridSpan a b c R := by
  have H := shifted_block ha hq hp hP data hv (show p*n≤R by omega)
  have hx : c≤cap a q p R :=
    (Nat.le_div_iff_mul_le (by omega : 0<q*a-p)).mpr (by rwa [Nat.mul_comm])
  apply grid_of_complex
  apply span_project_last hx
  apply complex_of_grid
  apply grid_of_realized
  rw [hb]
  rcases ht with h|h
  · rw [h,Nat.add_zero]
    exact H.close (by omega)
  · have M := (Piece.matrix hs h).copies d (by omega)
    exact (H.add M hr).close hr

/-- A concrete rate is available throughout this band. In particular,
the following gate requires no seed or geometric input from the caller. -/
theorem supply (ha : 13≤a) (ha' : a≤24) (hq : q=2 ∨ q=3)
    (hl : q<p) (hu : p+3*q<q*a) (hm : p%q≠0) :
    Record a q p (start30 q p) ∧ NatRealized a q q 0 0 (q*a-p) p := by
  constructor
  · by_cases hj : 2*p≤q*a
    · apply backHit _ ha ha' hl hj hm
      rcases hq with rfl|rfl
      · exact backTwos
      · exact backThrees
    · rw [show start30 q p=65 by
        unfold start30; split
        · rename_i hc; rw [hc.1] at hj; omega
        · rfl]
      apply hit_record _ ha ha' (by omega) hu hm
      rcases hq with rfl|rfl
      · exact rows2
      · exact rows3
  · rcases hq with rfl|rfl
    · exact pure_two (by omega) (by omega) (by omega) (by omega)
    · exact pure_three (by omega) (by omega) (by omega) hm

def ShiftGate (a b c R : ℕ) : Prop :=
  ∃ q p n d s : ℕ, (q=2 ∨ q=3) ∧ q<p ∧ p+3*q<q*a ∧ p%q≠0 ∧
    start30 q p ≤ q*n ∧ b=q*n+d ∧ s≤a ∧ p*n+s*d≤R ∧
    (q*a-p)*c ≤ p*(a-2)+q*R ∧ (d=0 ∨ s+(a-s)*(cap a q p R-s)≤R)

theorem grid_of_shift (ha : 13≤a) (ha' : a≤24) (h : ShiftGate a b c R) :
    GridSpan a b c R := by
  obtain ⟨q,p,n,d,s,hq,hl,hu,hm,hv,hb,hs,hr,hC,ht⟩ := h
  obtain ⟨data,hP⟩ := supply ha ha' hq hl hu hm
  exact shifted_grid (by omega) (by omega) (by omega) hP data hv hb hs hr hC ht

theorem wide_shift (ha : 13≤a) (ha' : a≤24)
    (h : ShiftGate a b c (expected a b c) ∨ ShiftGate a c b (expected a b c)) :
    SpanAt a b c := by
  apply complex_of_grid
  rcases h with h|h
  · exact grid_of_shift ha ha' h
  · exact Boundary.Matching.swap_last (grid_of_shift ha ha' h)

#print axioms shifted_seed
#print axioms shifted_block
#print axioms shifted_grid
#print axioms supply
#print axioms grid_of_shift
#print axioms wide_shift
end RectangularH3.Wide29
