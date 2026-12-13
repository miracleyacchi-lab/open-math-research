import ResearchVerification.Friedland.RectH2.LocalParameters

/-! Paper §§3,4.1–4.3: exact scalar budgets of the combined elimination
and the two nonbalanced path choices. These are the arithmetic parts,
not assertions of the structured Kronecker rank theorem. -/
namespace ResearchVerification.Friedland.RectH2.SecondaryArithmetic

theorem quotient_at_least_three (G a t x : ℕ)
    (ha : 0 < a) (hx : x < a) (hG : G=t*a+x)
    (h : 3*a ≤ G) : 3 ≤ t := by
  by_contra! ht
  interval_cases t <;> omega

/-- The failed balanced high/low ratio, with x=2h+e, yields all
ratio and parity bounds needed by the paper's §3 template. -/
theorem template_bounds (h k n w e : ℕ)
    (hk : 1 ≤ k) (_hw : 1 ≤ w) (he : e ≤ 1)
    (hlarge : 11*k < 3*(2*h+e)) (hn : 11*w < 3*n) :
    h > k ∧ 5*k ≤ 3*h ∧ 2*h ≤ 5*(h-k) ∧
    n > 2*w ∧ 2*n ≤ 5*(n-2*w) ∧ w ≤ n-2*w := by
  have H : 5*k ≤ 3*h := by omega
  exact ⟨by omega,H,by omega,by omega,by omega,by omega⟩

/-- HIGH path counts; the total path length and number of paths agree
with the original balanced parameters x=2h+e and y=k. -/
theorem high_counts (t h k e : ℤ) :
    h+e+(h+k)=2*h+e+k ∧
    h*(t+2)+e*(t+1)+(h+k)*t=t*(2*h+e+k)+(2*h+e) := by
  constructor <;> ring

/-- LOW path counts with w=2h+e and z=k. -/
theorem low_counts (t h k e : ℤ) :
    (h+k)+e+h=2*h+e+k ∧
    (h+k)*(t+1)+e*t+h*(t-1)=t*(2*h+e+k)+k := by
  constructor <;> ring

/-- Both unbalanced choices have the same signed secondary dimension
defect as the corresponding balanced pair (after swapping the axes in LOW). -/
theorem secondary_defect (h k n w e : ℤ) :
    (h+k)*n-(h*n+2*h*w+e*w)=k*n-(2*h+e)*w := by ring

/-- The §3 combined rank identity, in signed arithmetic so no
truncated subtraction obscures the dimension calculation. -/
theorem primary_rank_identity (h k n w : ℤ) :
    2*h*w+k*n+min (h*(n-2*w)) ((h-k)*n) =
      min ((h+k)*n) (h*(n+2*w)) := by
  by_cases hh : h*(n-2*w) ≤ (h-k)*n
  · have H : (h+k)*n ≤ h*(n+2*w) := by nlinarith only [hh]
    rw [min_eq_left hh,min_eq_left H]
    ring
  · have hh' : (h-k)*n ≤ h*(n-2*w) := le_of_lt (lt_of_not_ge hh)
    have H : h*(n+2*w) ≤ (h+k)*n := by nlinarith only [hh']
    rw [min_eq_right hh',min_eq_right H]
    ring

/-- The image dimension of the contraction after the primary equations. -/
theorem contraction_dimension (h f N n κ : ℤ)
    (hκ : κ=h*N-f*n) :
    κ-max 0 ((h-1)*N-f*n)=min κ N := by
  have he : (h-1)*N-f*n=κ-N := by nlinarith only [hκ]
  rw [he]
  by_cases H : κ ≤ N
  · rw [max_eq_left (sub_nonpos.mpr H),min_eq_left H,sub_zero]
  · have H' : N ≤ κ := le_of_lt (lt_of_not_ge H)
    rw [max_eq_right (sub_nonneg.mpr H'),min_eq_right H']
    ring

section BalancedIntervals

/-- Counting by floor differences: the actual balanced periodic
word used in the Fourier/Hall argument, with arbitrary integer start. -/
def balancedPrefix (p m a : ℤ) : ℤ := (a*p)/m

def balancedCount (p m a l : ℤ) : ℤ :=
  balancedPrefix p m (a+l)-balancedPrefix p m a

/-- The count of an interval differs from its length times density
by strictly less than one. The integer inequalities keep the
denominator explicit, including intervals crossing the cyclic seam. -/
theorem balanced_count_error (p m a l : ℤ) (hm : 0<m) :
    l*p-m < balancedCount p m a l*m ∧
      balancedCount p m a l*m < l*p+m := by
  have h₁ := Int.ediv_add_emod ((a+l)*p) m
  have h₂ := Int.ediv_add_emod (a*p) m
  have h₃ := Int.emod_nonneg ((a+l)*p) (ne_of_gt hm)
  have h₄ := Int.emod_lt_of_pos ((a+l)*p) hm
  have h₅ := Int.emod_nonneg (a*p) (ne_of_gt hm)
  have h₆ := Int.emod_lt_of_pos (a*p) hm
  unfold balancedCount balancedPrefix
  constructor <;> nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆]

/-- Each unit interval contains zero or one mark when 0≤p≤m.
Thus the prefix differences really define a binary balanced word. -/
theorem balanced_bit (p m a : ℤ) (hm : 0<m) (hp : 0≤p) (hpm : p≤m) :
    balancedCount p m a 1=0 ∨ balancedCount p m a 1=1 := by
  have he := balanced_count_error p m a 1 hm
  simp only [one_mul] at he
  have hl : 0≤balancedCount p m a 1 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show balancedCount p m a 1≤ -1 by omega) (le_of_lt hm)
    nlinarith only [he.1,h',hp]
  have hu : balancedCount p m a 1≤1 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show 2≤balancedCount p m a 1 by omega) (le_of_lt hm)
    nlinarith only [he.2,h',hpm]
  omega

/-- Telescoping the actual counts along consecutive intervals. -/
theorem balanced_count_add (p m a l k : ℤ) :
    balancedCount p m a (l+k)=balancedCount p m a l+balancedCount p m (a+l) k := by
  unfold balancedCount balancedPrefix
  rw [← add_assoc]
  ring

/-- Exactly p marks occur in any complete period. This also proves
that the count is independent of the starting residue. -/
theorem balanced_period_count (p m a : ℤ) (hm : 0<m) :
    balancedCount p m a m=p := by
  have he := balanced_count_error p m a m hm
  have hl : p≤balancedCount p m a m := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show balancedCount p m a m≤p-1 by omega) (le_of_lt hm)
    nlinarith only [he.1,h']
  have hu : balancedCount p m a m≤p := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show p+1≤balancedCount p m a m by omega) (le_of_lt hm)
    nlinarith only [he.2,h']
  omega

/-- The literal binary word is periodic, not merely of the right
average density. Apply telescoping in both orders. -/
theorem balanced_count_periodic (p m a l : ℤ) (hm : 0<m) :
    balancedCount p m (a+m) l=balancedCount p m a l := by
  have h₁ := balanced_count_add p m a m l
  have h₂ := balanced_count_add p m a l m
  rw [balanced_period_count p m a hm] at h₁
  rw [balanced_period_count p m (a+l) hm] at h₂
  rw [add_comm l m] at h₂
  omega

/-- The Hall interval inequality from canonical paper §2(a).
The smaller density is p/m, the larger is q/n, and s=w-1.
The width bonus s*q≥n pays for the two strict rounding errors.
The intervals can start at different residues; no alignment or
coprimality assumption is necessary. -/
theorem balanced_hall_interval (p m q n a b l s : ℤ)
    (hm : 0<m) (hn : 0<n) (hl : 0≤l)
    (hd : p*n≤q*m) (hs : n≤s*q) :
    balancedCount p m a l≤balancedCount q n b (l+s) := by
  have hleft := (balanced_count_error p m a l hm).2
  have hright := (balanced_count_error q n b (l+s) hn).1
  have hd' := mul_le_mul_of_nonneg_left hd hl
  have hs' := mul_le_mul_of_nonneg_right hs (le_of_lt hm)
  by_contra! h
  have hgap : balancedCount q n b (l+s)+1≤balancedCount p m a l := by omega
  -- First compare the integer count of the longer interval against
  -- l*p/m. The bonus gives the weak inequality without rounding.
  have hr' := mul_lt_mul_of_pos_right hright hm
  have hq : l*p*n < balancedCount q n b (l+s)*n*m := by
    nlinarith only [hr',hd',hs']
  have hq' : l*p < balancedCount q n b (l+s)*m := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh (le_of_lt hn)
    nlinarith only [hh',hq]
  have hg := mul_le_mul_of_nonneg_right hgap (le_of_lt hm)
  nlinarith only [hg,hleft,hq']

/-- The prefix-difference count equals the sum of the literal bits
over an arbitrary finite interval, including an interval crossing
one or several period boundaries. -/
theorem balanced_count_sum (p m a : ℤ) (l : ℕ) :
    balancedCount p m a (l:ℤ) =
      ∑ j ∈ Finset.range l, balancedCount p m (a+(j:ℤ)) 1 := by
  induction l with
  | zero => simp [balancedCount]
  | succ l ih =>
    rw [Nat.cast_succ,balanced_count_add,ih,Finset.sum_range_succ]

/-- The actual occupied positions in the lifted interval. -/
def balancedPositions (p m a : ℤ) (l : ℕ) : Finset ℕ :=
  (Finset.range l).filter (fun j => balancedCount p m (a+(j:ℤ)) 1=1)

/-- The floor-difference formula counts these positions exactly,
not merely an abstract estimate for an unknown set. -/
theorem balanced_positions_card (p m a : ℤ) (l : ℕ)
    (hm : 0<m) (hp : 0≤p) (hpm : p≤m) :
    ((balancedPositions p m a l).card:ℤ)=balancedCount p m a (l:ℤ) := by
  rw [balanced_count_sum]
  symm
  calc
    _ = ∑ j ∈ Finset.range l,
        if balancedCount p m (a+(j:ℤ)) 1=1 then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rcases balanced_bit p m (a+(j:ℤ)) hm hp hpm with hh|hh <;> simp [hh]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [balancedPositions]

/-- Actual finite-set cardinality inequality for the original Hall
interval comparison. Both sets are literal occupied positions
in their respective balanced periodic words. -/
theorem balanced_positions_hall (p m q n a b : ℤ) (l s : ℕ)
    (hm : 0<m) (hn : 0<n) (hp : 0≤p) (hpm : p≤m)
    (hq : 0≤q) (hqn : q≤n)
    (hd : p*n≤q*m) (hs : n≤(s:ℤ)*q) :
    (balancedPositions p m a l).card≤
      (balancedPositions q n b (l+s)).card := by
  have H := balanced_hall_interval p m q n a b (l:ℤ) (s:ℤ)
    hm hn (by positivity) hd hs
  rw [← Nat.cast_add,
    ← balanced_positions_card p m a l hm hp hpm,
    ← balanced_positions_card q n b (l+s) hn hq hqn] at H
  exact_mod_cast H

end BalancedIntervals

#print axioms balanced_count_sum
#print axioms balanced_positions_card
#print axioms balanced_positions_hall
#print axioms balanced_count_error
#print axioms balanced_bit
#print axioms balanced_count_add
#print axioms balanced_period_count
#print axioms balanced_count_periodic
#print axioms balanced_hall_interval

#print axioms quotient_at_least_three
#print axioms template_bounds
#print axioms high_counts
#print axioms low_counts
#print axioms secondary_defect
#print axioms primary_rank_identity
#print axioms contraction_dimension
end ResearchVerification.Friedland.RectH2.SecondaryArithmetic
