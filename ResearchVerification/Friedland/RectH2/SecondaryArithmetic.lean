import ResearchVerification.Friedland.RectH2.LocalParameters
import Mathlib.Combinatorics.Hall.Finite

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

section HallIntervalUnion
open Finset

/-- Actual finite neighbourhood of a set of starting positions,
with forward edges of displacement 0,...,s. -/
noncomputable def bandNeighbours (B S : Finset ℕ) (s : ℕ) : Finset ℕ := by
  classical
  exact B.filter (fun x => ∃ a ∈ S, a≤x ∧ x≤a+s)

theorem mem_bandNeighbours (B S : Finset ℕ) (s x : ℕ) :
    x∈bandNeighbours B S s ↔ x∈B ∧ ∃ a∈S, a≤x ∧ x≤a+s := by
  classical
  simp [bandNeighbours]

theorem bandNeighbours_mono (B : Finset ℕ) (s : ℕ)
    {S T : Finset ℕ} (h : S⊆T) :
    bandNeighbours B S s ⊆ bandNeighbours B T s := by
  intro x hx
  obtain ⟨hb,a,ha,h₁,h₂⟩ := (mem_bandNeighbours B S s x).mp hx
  exact (mem_bandNeighbours B T s x).mpr ⟨hb,a,h ha,h₁,h₂⟩

/-- Hall's condition for ALL subsets on the lifted integer line.
If the union of forward windows has a gap, separate at the gap
and use disjoint neighbourhoods. Otherwise its whole span is
covered and the single interval inequality is enough. This is
the interval-component argument in the canonical paper. -/
theorem band_hall_of_intervals (A B : Finset ℕ) (s : ℕ)
    (hint : ∀ lo hi : ℕ, lo∈A → hi∈A → lo≤hi →
      (A.filter (fun x => lo≤x ∧ x≤hi)).card ≤
        (B.filter (fun x => lo≤x ∧ x≤hi+s)).card) :
    ∀ S : Finset ℕ, S⊆A → S.card≤(bandNeighbours B S s).card := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | h S ih =>
    intro hS
    by_cases hne : S.Nonempty
    · let lo := S.min' hne
      let hi := S.max' hne
      have hlo : lo∈S := S.min'_mem hne
      have hhi : hi∈S := S.max'_mem hne
      have hbounds (a : ℕ) (ha : a∈S) : lo≤a ∧ a≤hi :=
        ⟨S.min'_le a ha,S.le_max' a ha⟩
      have hle : lo≤hi := (hbounds hi hhi).1
      by_cases hgap : ∃ c : ℕ, lo≤c ∧ c≤hi+s ∧
          ¬ (∃ a∈S, a≤c ∧ c≤a+s)
      · obtain ⟨c,hcl,hch,hc⟩ := hgap
        let L := S.filter (fun a => a≤c)
        let R := S.filter (fun a => c<a)
        have hL : L⊆S := Finset.filter_subset _ _
        have hR : R⊆S := Finset.filter_subset _ _
        have hleft (a : ℕ) (ha : a∈L) : a+s<c := by
          have ha' := Finset.mem_filter.mp ha
          by_contra! hn
          exact hc ⟨a,ha'.1,ha'.2,hn⟩
        have hright (a : ℕ) (ha : a∈R) : c<a :=
          (Finset.mem_filter.mp ha).2
        have hLlt : L⊂S := by
          apply lt_of_le_of_ne hL
          intro he
          have hm : hi∈L := by rw [he]; exact hhi
          have h := hleft hi hm
          omega
        have hRlt : R⊂S := by
          apply lt_of_le_of_ne hR
          intro he
          have hm : lo∈R := by rw [he]; exact hlo
          have h := hright lo hm
          omega
        have hU : L∪R=S := by
          ext a
          simp only [L,R,Finset.mem_union,Finset.mem_filter]
          constructor
          · rintro (⟨ha,_⟩|⟨ha,_⟩) <;> exact ha
          · intro ha
            by_cases hh : a≤c
            · exact Or.inl ⟨ha,hh⟩
            · exact Or.inr ⟨ha,by omega⟩
        have hdis : Disjoint L R := by
          apply Finset.disjoint_left.mpr
          intro a ha hb
          have h₁ := (Finset.mem_filter.mp ha).2
          have h₂ := hright a hb
          omega
        have hNdis : Disjoint (bandNeighbours B L s) (bandNeighbours B R s) := by
          apply Finset.disjoint_left.mpr
          intro x hx hy
          obtain ⟨_,a,ha,_,hax⟩ := (mem_bandNeighbours B L s x).mp hx
          obtain ⟨_,b,hb,hbx,_⟩ := (mem_bandNeighbours B R s x).mp hy
          have h₁ := hleft a ha
          have h₂ := hright b hb
          omega
        have hNsub : bandNeighbours B L s ∪ bandNeighbours B R s ⊆
            bandNeighbours B S s :=
          Finset.union_subset (bandNeighbours_mono B s hL) (bandNeighbours_mono B s hR)
        have h₁ := ih L hLlt (hL.trans hS)
        have h₂ := ih R hRlt (hR.trans hS)
        have h₃ := Finset.card_le_card hNsub
        rw [Finset.card_union_of_disjoint hNdis] at h₃
        have h₄ := Finset.card_union_of_disjoint hdis
        rw [hU] at h₄
        omega
      · have hcover (x : ℕ) (hx₁ : lo≤x) (hx₂ : x≤hi+s) :
            ∃ a∈S, a≤x ∧ x≤a+s := by
          by_contra hh
          exact hgap ⟨x,hx₁,hx₂,hh⟩
        have hAsub : S⊆A.filter (fun x => lo≤x ∧ x≤hi) := by
          intro a ha
          exact Finset.mem_filter.mpr ⟨hS ha,hbounds a ha⟩
        have hBsub : B.filter (fun x => lo≤x ∧ x≤hi+s) ⊆
            bandNeighbours B S s := by
          intro x hx
          obtain ⟨hb,h₁,h₂⟩ := Finset.mem_filter.mp hx
          exact (mem_bandNeighbours B S s x).mpr ⟨hb,hcover x h₁ h₂⟩
        exact (Finset.card_le_card hAsub).trans
          ((hint lo hi (hS hlo) (hS hhi) hle).trans (Finset.card_le_card hBsub))
    · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he]

/-- Use Mathlib's finite Hall theorem. The interval hypothesis is
enough to produce an injective assignment on the whole finite
lifted source set. No matching is assumed as an extra premise. -/
theorem band_matching_of_intervals (A B : Finset ℕ) (s : ℕ)
    (hint : ∀ lo hi : ℕ, lo∈A → hi∈A → lo≤hi →
      (A.filter (fun x => lo≤x ∧ x≤hi)).card ≤
        (B.filter (fun x => lo≤x ∧ x≤hi+s)).card) :
    ∃ f : A → ℕ, Function.Injective f ∧
      ∀ a : A, f a∈B ∧ a.val≤f a ∧ f a≤a.val+s := by
  classical
  let t (a : A) := B.filter (fun x => a.val≤x ∧ x≤a.val+s)
  have hH : ∀ S : Finset A, S.card≤(S.biUnion t).card := by
    intro S
    let V := S.image (fun a : A => a.val)
    have hV : V⊆A := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      exact a.property
    have h := band_hall_of_intervals A B s hint V hV
    have hc : V.card=S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    have hN : bandNeighbours B V s=S.biUnion t := by
      ext x
      rw [mem_bandNeighbours,Finset.mem_biUnion]
      constructor
      · rintro ⟨hb,a,ha,h₁,h₂⟩
        obtain ⟨a',ha',he⟩ := Finset.mem_image.mp ha
        exact ⟨a',ha',Finset.mem_filter.mpr ⟨hb,by simpa [he] using h₁,by simpa [he] using h₂⟩⟩
      · rintro ⟨a,ha,hx⟩
        obtain ⟨hb,h₁,h₂⟩ := Finset.mem_filter.mp hx
        exact ⟨hb,a.val,Finset.mem_image.mpr ⟨a,ha,rfl⟩,h₁,h₂⟩
    rwa [hc,hN] at h
  obtain ⟨f,hf,hm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hH
  exact ⟨f,hf,fun a => Finset.mem_filter.mp (hm a)⟩

end HallIntervalUnion

section BalancedLineMatching
open Finset

/-- A subinterval of the actual occupied-position set is a translate
of the same balanced word with its shifted origin. No endpoint
rounding or missing residue is introduced. -/
theorem balanced_filter_interval (p m a : ℤ) (L lo hi : ℕ)
    (hle : lo≤hi) (hhi : hi<L) :
    (balancedPositions p m a L).filter (fun x => lo≤x ∧ x≤hi) =
      (balancedPositions p m (a+(lo:ℤ)) (hi-lo+1)).image (fun j => lo+j) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hlo,hxhi⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hbit⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_image.mpr ⟨x-lo,Finset.mem_filter.mpr ⟨?_,?_⟩,by omega⟩
    · exact Finset.mem_range.mpr (by omega)
    · change balancedCount p m (a+(lo:ℤ)+((x-lo:ℕ):ℤ)) 1=1
      have he : a+(lo:ℤ)+((x-lo:ℕ):ℤ)=a+(x:ℤ) := by
        rw [Nat.cast_sub hlo]
        ring
      rw [he]
      exact hbit
  · intro hx
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hx
    obtain ⟨hj,hbit⟩ := Finset.mem_filter.mp hj
    have hjlt := Finset.mem_range.mp hj
    have hxe : lo≤x ∧ x≤hi := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,hxe⟩
    · exact Finset.mem_range.mpr (by omega)
    · change balancedCount p m (a+(x:ℤ)) 1=1
      rw [← he,Nat.cast_add,← add_assoc]
      exact hbit

/-- The comparison for each actual subinterval follows from the
previous balancedPositions cardinality theorem by translation. -/
theorem balanced_line_intervals (p m q n a b : ℤ) (L s : ℕ)
    (hm : 0<m) (hn : 0<n) (hp : 0≤p) (hpm : p≤m)
    (hq : 0≤q) (hqn : q≤n)
    (hd : p*n≤q*m) (hs : n≤(s:ℤ)*q) :
    ∀ lo hi : ℕ, lo∈balancedPositions p m a L →
      hi∈balancedPositions p m a L → lo≤hi →
      ((balancedPositions p m a L).filter (fun x => lo≤x ∧ x≤hi)).card ≤
        ((balancedPositions q n b (L+s)).filter (fun x => lo≤x ∧ x≤hi+s)).card := by
  classical
  intro lo hi _ hh hle
  have hhi : hi<L := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
  rw [balanced_filter_interval p m a L lo hi hle hhi,
    balanced_filter_interval q n b (L+s) lo (hi+s) (by omega) (by omega)]
  have hinj : Function.Injective (fun j : ℕ => lo+j) := by
    intro i j hij
    omega
  rw [Finset.card_image_of_injective _ hinj,Finset.card_image_of_injective _ hinj]
  have he : hi+s-lo+1=hi-lo+1+s := by omega
  rw [he]
  exact balanced_positions_hall p m q n (a+(lo:ℤ)) (b+(lo:ℤ))
    (hi-lo+1) s hm hn hp hpm hq hqn hd hs

/-- Actual matching of the original balanced periodic words on a
finite lifted interval with the forward boundary buffer s. The
closed cyclic orbit still requires cutting at an uncovered point
or using the total orbit count; this is not yet the cyclic theorem. -/
theorem balanced_line_matching (p m q n a b : ℤ) (L s : ℕ)
    (hm : 0<m) (hn : 0<n) (hp : 0≤p) (hpm : p≤m)
    (hq : 0≤q) (hqn : q≤n)
    (hd : p*n≤q*m) (hs : n≤(s:ℤ)*q) :
    ∃ f : balancedPositions p m a L → ℕ, Function.Injective f ∧
      ∀ x : balancedPositions p m a L,
        f x∈balancedPositions q n b (L+s) ∧ x.val≤f x ∧ f x≤x.val+s := by
  exact band_matching_of_intervals _ _ s
    (balanced_line_intervals p m q n a b L s hm hn hp hpm hq hqn hd hs)

end BalancedLineMatching

#print axioms balanced_filter_interval
#print axioms balanced_line_intervals
#print axioms balanced_line_matching

#print axioms mem_bandNeighbours
#print axioms bandNeighbours_mono
#print axioms band_hall_of_intervals
#print axioms band_matching_of_intervals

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
