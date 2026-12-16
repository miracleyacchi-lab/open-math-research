import WideContact31
import WideAllTail32
import WideContactCost32

/-! Arbitrary denominators with true matrix residuals. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c q p d m n k R : ℕ}

/-- Split off the d exceptional columns. Each takes a−1 owners;
the remaining columns use the arbitrary-length pure chart. -/
theorem all_contact_grid (ha : 3≤a) (hq : 0<q)
    (hp : q+1+p=q*a) (hb : b=q*(m*k)+d)
    (h₀ : 1+(a-1)*(q*m-1) ≤ p*m)
    (hr : p*(m*k)+(a-1)*d≤R) (hs : a-1≤R) (hc : c≤R) (hpm : p*m≤R)
    (h₂ : (q+1)*(c-p*m)≤q*(R-p*m)) :
    GridSpan a b c R := by
  have H := matrix_frame (by omega) h₀
  have G := pure_cross (all_tail hq ha hp h₂) m
  have B : Block a (p*m+(c-p*m)) q p R m := by
    have K := realized_nat_split a (q*m) (p*m) (c-p*m) (p*m) 0 0 0 0 (R-p*m) 0
      H (by rw [Nat.zero_add]; exact G)
    simpa only [Block,Nat.add_zero,Nat.zero_add] using K
  let C := p*m+(c-p*m)
  have P : Piece a (q*(m*k)) C R (p*(m*k)) := block_repeat B k (by omega)
  have M : Piece a 1 C R (a-1) := by
    apply Piece.matrix (by omega)
    rw [show a-(a-1)=1 by omega,Nat.one_mul]
    unfold C
    omega
  have diag := (P.add (M.copies d (by omega)) hr).close hr
  rw [←hb] at diag
  have htop : c≤C := by unfold C; omega
  exact grid_of_complex (span_project_last htop (complex_of_grid (grid_of_realized diag)))

/-- n=E−b is a positive multiple of a−2. No bounded first axis,
denominator bound, width threshold or finite rank input is needed.
When the residual width d is zero the last inequality is automatic. -/
theorem arbitrary_contact (H : Strict a b c) (hq : 0<q) (hk : 0<k)
    (he : deficit a b c=b+(a-2)*k) (hb : b=q*((a-2)*k)+d)
    (hs : d*(a-2+c)≤q*slack32 a b c) : SpanAt a b c := by
  have ha := H.first
  have hab := H.ordered₁
  have hbc := H.ordered₂
  have hcr := (ceiling_bounds H).1
  let p := q*a-(q+1)
  have hp : q+1+p=q*a := by
    have h := Nat.mul_le_mul_left q ha
    unfold p; omega
  obtain ⟨hR,hr⟩ := split_owners H hp he hb
  have hT := pay_remainder H hp hr hs
  have hm : 0<a-2 := by omega
  have hpm : p*(a-2)≤expected a b c := by
    rw [hR,←Nat.mul_assoc p]
    exact (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_add_right _ _)
  obtain ⟨h₀,h₁⟩ := contact_shape (by omega) hq hm hp (by ring)
  apply complex_of_grid
  apply all_contact_grid (by omega) hq hp hb h₀.le hR.ge (by omega) hcr.le hpm
  have hg := Nat.mul_le_mul_left q hpm
  rw [Nat.mul_sub (q+1) c,Nat.mul_sub q (expected a b c),h₁]
  omega

/-- Wrapper in the input dimensions alone. No search over charges
or auxiliary choices is required. -/
theorem arbitrary_remainder (H : Strict a b c)
    (hl : b<deficit a b c) (hu : deficit a b c≤2*b)
    (hm : a-2∣deficit a b c-b)
    (hs : b%(deficit a b c-b)*(a-2+c) ≤ b/(deficit a b c-b)*slack32 a b c) :
    SpanAt a b c := by
  obtain ⟨k,hk⟩ := hm
  have h : 0<k := by
    by_contra! h
    rw [show k=0 by omega,Nat.mul_zero] at hk
    omega
  let n := deficit a b c-b
  have hn : 0<n := by unfold n; omega
  have hq : 0<b/n := Nat.div_pos (by unfold n; omega) hn
  apply arbitrary_contact (d:=b%n) H hq h (by omega) _ hs
  rw [←hk,Nat.mul_comm (b/n)]
  exact (Nat.div_add_mod b n).symm

/-- No denominator restrictions at all on the exact rays. -/
theorem all_exact_rays (H : Strict a b c) (hq : 0<q)
    (hb : q*(a-2)∣b) (he : q*deficit a b c=(q+1)*b) :
    SpanAt a b c := by
  obtain ⟨k,hk⟩ := hb
  rw [Nat.mul_assoc] at hk
  have h₀ := H.first
  have h₁ := H.ordered₁
  have ht : 0<k := by
    by_contra! h
    rw [show k=0 by omega,Nat.mul_zero,Nat.mul_zero] at hk
    omega
  have hd : deficit a b c=b+(a-2)*k := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [he,Nat.add_mul,Nat.one_mul,Nat.mul_add,←hk]
  exact arbitrary_contact (d:=0) H hq ht hd hk (by rw [Nat.zero_mul]; omega)

#print axioms all_contact_grid
#print axioms arbitrary_contact
#print axioms arbitrary_remainder
#print axioms all_exact_rays
end RectangularH3.Wide29
