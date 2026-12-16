import WideFrames29
import WideArithmetic29
import WideRecord29
import SplitGridBridge26
import PlateauEndpoint

/-! The block theorem does not add a rank hypothesis: the geometric
inputs are a finite family of checked split derivations and one pure square.
No c-endpoint must itself be an admissible H3 instance. -/
namespace RectangularH3.Wide29
open Split26

variable {a b c q p v t n : ℕ}

theorem seed_block (ha : 2≤a) (hq : 0<q) (hp : p<q*a)
    (hP : NatRealized a q q 0 0 (q*a-p) p)
    (hs : SeedList a q p v t) (hv : v≤q*n) :
    Block a (p*(a+q*n-2)/(q*a-p)) q p (p*n) t := by
  let C := p*(a+q*n-2)/(q*a-p)
  have hD : 0<q*a-p := by omega
  obtain ⟨w,y,he,hu,hy,r⟩ := hs (C%q) (Nat.mod_lt _ hq)
  have hw : w≤C := (Nat.le_div_iff_mul_le hD).mpr (by
    rw [Nat.mul_comm]
    exact hu.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨k,hk⟩ := same_residue hw he
  have hd : (q*a-p)*(w+q*k) ≤ p*(a+q*n-2) := by
    rw [←hk]
    exact Nat.mul_div_le _ _
  have H := seed_budget ha hy hd
  change NatRealized a (q*t) C (p*t) 0 (p*n-p*t) 0
  rw [hk]
  exact moreY (extendC hP (route_sound small_realized r) k) (by omega)

theorem chart (ha : 2≤a) (hq : 0<q) (hp : p<q*a)
    (hP : NatRealized a q q 0 0 (q*a-p) p)
    (data : Record a q p v) (hv : v≤q*n) :
    NatRealized a (q*n) (p*(a+q*n-2)/(q*a-p)) (p*n) 0 0 0 := by
  obtain ⟨m,hm,hb,hs,ht⟩ := data
  have hn : m*(m-1)≤n := Nat.le_of_mul_le_mul_left (hb.trans hv) hq
  obtain ⟨i,j,he⟩ := coin hm hn
  have he' : p*(m*i+(m+1)*j) ≤ p*n := by rw [←he]
  have hl : p*(m*i) ≤ p*n := by rw [Nat.mul_add p (m*i)] at he'; omega
  have hr : p*((m+1)*j) ≤ p*n := by rw [Nat.mul_add p (m*i)] at he'; omega
  have h := block_add (block_repeat (seed_block ha hq hp hP hs hv) i hl)
    (block_repeat (seed_block ha hq hp hP ht hv) j hr) he'
  rw [←he] at h
  unfold Block at h
  rwa [Nat.sub_self] at h

theorem span_ratio (H : Strict a b c) (hq : 0<q) (hp : p<q*a)
    (hP : NatRealized a q q 0 0 (q*a-p) p)
    (data : Record a q p v) (hv : v≤b) (hb : b=q*n)
    (hr : expected a b c=p*n) : SpanAt a b c := by
  subst b
  have ha := H.first
  have hab := H.ordered₁
  have hn : 0<n := by
    by_contra! h
    rw [show n=0 by omega,Nat.mul_zero] at hab
    omega
  have hc : a*(q*n)*c ≤ (a+q*n+c-2)*expected a (q*n) c :=
    (_root_.ceilDiv_le_iff_le_mul (by omega : 0<a+q*n+c-2)).mp le_rfl
  rw [hr, show a+q*n+c-2=a+q*n-2+c by omega] at hc
  have hu := upper_ratio (D:=q*a-p) hn (by omega) hc
  have htop : c≤p*(a+q*n-2)/(q*a-p) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  unfold SpanAt
  rw [hr]
  exact span_project_last htop (complex_of_grid (grid_of_realized
    (chart (by omega) hq hp hP data hv)))

theorem exact_half (H : Strict a b c) (data : Record a 2 p v) (hv : v≤b)
    (h₀ : 3≤p) (h₁ : p+3≤2*a) (h₂ : p%2=1)
    (he : 2*expected a b c=p*b) : GridSpan a b c (expected a b c) := by
  have hb : b%2=0 := by
    have hm : p*b%2=0 := by rw [←he]; omega
    rw [Nat.mul_mod p b 2,h₂] at hm
    omega
  have he' : expected a b c=p*(b/2) := by
    have hi : 2*(p*(b/2))=p*b := by
      rw [Nat.mul_left_comm,show 2*(b/2)=b by omega]
    omega
  exact grid_of_complex (span_ratio (n:=b/2) H (by omega) (by omega)
    (pure_two (by omega) (by omega) h₀ h₂) data hv (by omega) he')

theorem exact_third (H : Strict a b c) (data : Record a 3 p v) (hv : v≤b)
    (h₀ : 4≤p) (h₁ : p+4≤3*a) (h₂ : p%3≠0)
    (he : 3*expected a b c=p*b) : GridSpan a b c (expected a b c) := by
  have hb : b%3=0 := by
    have hm : p*b%3=0 := by rw [←he]; omega
    rw [Nat.mul_mod p b 3] at hm
    rcases (show p%3=1 ∨ p%3=2 by omega) with hp|hp <;> rw [hp] at hm <;> omega
  have he' : expected a b c=p*(b/3) := by
    have hi : 3*(p*(b/3))=p*b := by
      rw [Nat.mul_left_comm,show 3*(b/3)=b by omega]
    omega
  exact grid_of_complex (span_ratio (n:=b/3) H (by omega) (by omega)
    (pure_three (by omega) (by omega) h₀ h₂) data hv (by omega) he')

#print axioms seed_block
#print axioms chart
#print axioms span_ratio
#print axioms exact_half
#print axioms exact_third
end RectangularH3.Wide29
