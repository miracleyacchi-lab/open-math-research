import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionUniformBands
import ResearchVerification.Friedland.SquareH2.OddFixedAllocation
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedHead

/-! Connect the thirteen verified rational bands to the actual retained
floor allocations. No old finite anchor or satellite rank library.
The odd geometric theorem still has the explicit normalized-overmark
premise; the even theorem is unconditional. Staged source candidate. -/
namespace ResearchVerification.Friedland.SquareH2.RefinedAllocationBridge

open SquareWidthAnchors EvenCountSchedule
open EvenFixedAllocation (Pack Packed pack4 pack5 pack4_ok pack5_ok
  pack4_zero pack5_zero weight)
open RefinedUniformBands
open scoped BigOperators Nat

/-- A common rational frame for the exact critical rank, independent
of whether the first-axis decomposition begins with a pair or triple. -/
structure RankFrame (a m r f : ℚ) : Prop where
  lo : a*m*m ≤ (a+2*m-2)*r
  hi : (a+2*m-2)*r < a*m*m+(a+2*m-2)
  avg : f*(m-1)=m*m-r

def avg (a m : ℕ) : ℚ :=
  ((m*m-expected a m:ℕ):ℚ)/((m:ℚ)-1)

theorem frame (a m : ℕ) (ha : 15 ≤ a) (hm : a ≤ m) :
    RankFrame a m (expected a m) (avg a m) := by
  let L := 2*m-2
  let r := expected a m
  obtain ⟨hr,hl,hh⟩ := SquareGroupedArithmetic.rounding_bounds a m (by omega) hm
  change r ≤ m*m at hr
  change a*m*m ≤ (a+L)*r at hl
  change (a+L)*r < a*m*m+(a+L) at hh
  have hlo : (a:ℚ)*m*m ≤ ((a:ℚ)+L)*r := by exact_mod_cast hl
  have hhi : ((a:ℚ)+L)*r < (a:ℚ)*m*m+((a:ℚ)+L) := by exact_mod_cast hh
  have hL : (L:ℚ)=2*(m:ℚ)-2 := by
    dsimp [L]
    rw [Nat.cast_sub (by omega : 2 ≤ 2*m)]
    push_cast
    ring
  rw [hL] at hlo hhi
  refine ⟨by linarith,by linarith,?_⟩
  unfold avg
  rw [div_mul_cancel₀ _ (by
    have H : (15:ℚ) ≤ m := by exact_mod_cast (show 15 ≤ m by omega)
    linarith)]
  rw [Nat.cast_sub hr,Nat.cast_mul]

-- Avoid order-cancellation API differences between the pinned Mathlib
-- and earlier versions. These lemmas use only positive multiplication.
private theorem cancel_le_right (x y z : ℚ) (hz : 0 < z)
    (h : x*z ≤ y*z) : x ≤ y := by
  by_contra! hxy
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hxy hz)

private theorem cancel_lt_right (x y z : ℚ) (hz : 0 < z)
    (h : x*z < y*z) : x < y := by
  by_contra! hxy
  exact (not_le_of_gt h) (mul_le_mul_of_nonneg_right hxy hz.le)

/-- Uniform exact rounding estimates. The auxiliary beta inequality
is also valid for an unbounded ratio band (beta=1/2).
The last inequality has a fixed 1/14 error, sufficient since m>=15. -/
theorem ratio_estimates (a m r f al be : ℚ)
    (ha : 15 ≤ a) (hm : a ≤ m)
    (hal : 1/3 ≤ al) (hbe : 1/3 ≤ be)
    (hA : al*(a+2*m) ≤ m) (hB : m ≤ be*(a+2*m))
    (F : RankFrame a m r f) :
    al*a*m+2*al^2*a ≤ r ∧
    2*al*m < f ∧
    f+al*(a-2) ≤ m ∧
    m-f < be*a-4*al*be+1/14 := by
  let D := a+2*m-2
  have hD : 0 < D := by dsimp [D]; linarith
  have hD3 : D ≤ 3*m := by dsimp [D]; linarith
  have hq : 0 < m-1 := by linarith
  have hm0 : 0 < m := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hal0 : 0 ≤ al := by linarith
  have hbe0 : 0 ≤ be := by linarith
  have hAD : al*D ≤ m-2*al := by dsimp [D]; linarith only [hA]
  have hAD' : al*D ≤ m := by linarith
  have hrlo : a*m*m ≤ D*r := F.lo
  have hrhi : D*r < a*m*m+D := F.hi
  have h1 := mul_le_mul_of_nonneg_right hAD (mul_nonneg ha0 hm0.le)
  have h2 := mul_le_mul_of_nonneg_right hAD'
    (mul_nonneg (show 0 ≤ 2*al by linarith) ha0)
  have hrank : al*a*m+2*al^2*a ≤ r := by
    apply cancel_le_right _ _ D hD
    nlinarith only [hrlo,h1,h2]
  have havg := congrArg (fun x : ℚ => D*x) F.avg
  have hid : D*m*m=a*m*m+2*m*m*(m-1) := by dsimp [D]; ring
  have hfupper : f*D ≤ 2*m*m := by
    apply cancel_le_right _ _ (m-1) hq
    nlinarith only [havg,hid,hrlo]
  have hflower : 2*m*m*(m-1)-D < f*D*(m-1) := by
    nlinarith only [havg,hid,hrhi]
  have hcoef : 3 < 4*al*(m-1) := by
    have H := mul_nonneg (sub_nonneg.mpr hal) hq.le
    nlinarith only [H,ha,hm]
  have hmargin := mul_lt_mul_of_pos_right hcoef hm0
  have h3 := mul_le_mul_of_nonneg_right hAD
    (mul_nonneg (show 0 ≤ 2*m by linarith) hq.le)
  have hflo : 2*al*m < f := by
    apply cancel_lt_right _ _ D hD
    apply cancel_lt_right _ _ (m-1) hq
    nlinarith only [h3,hmargin,hD3,hflower]
  have h4 := mul_le_mul_of_nonneg_right hAD' (show 0 ≤ a-2 by linarith)
  have hgap : f+al*(a-2) ≤ m := by
    apply cancel_le_right _ _ D hD
    have H : m*D=2*m*m+(a-2)*m := by dsimp [D]; ring
    nlinarith only [H,hfupper,h4]
  have hbD : m ≤ be*(D+2) := by dsimp [D]; linarith only [hB]
  have h5 := mul_le_mul_of_nonneg_right hbD (show 0 ≤ a-2 by linarith)
  have h6 := mul_le_mul_of_nonneg_right hAD' (show 0 ≤ 4*be by linarith)
  have he : be*(D+2)*(a-2)=be*a*D-4*be*m := by dsimp [D]; ring
  have hbprod : (a-2)*m ≤ (be*a-4*al*be)*D := by
    nlinarith only [h5,h6,he]
  have h7 := mul_le_mul_of_nonneg_right hbprod hq.le
  have h8 := mul_le_mul_of_nonneg_left (show (1:ℚ) ≤ (m-1)/14 by linarith) hD.le
  have h9 : m*D*(m-1)=2*m*m*(m-1)+(a-2)*m*(m-1) := by dsimp [D]; ring
  have hup : m-f < be*a-4*al*be+1/14 := by
    apply cancel_lt_right _ _ D hD
    apply cancel_lt_right _ _ (m-1) hq
    nlinarith only [hflower,h7,h8,h9]
  exact ⟨hrank,hflo,hgap,hup⟩

/-- All data of one actual ratio band, with the numerical group
sizes recorded as natural numbers for the retained allocation. -/
structure Region (w : Band) (a m G : ℕ) : Prop where
  valid : w.Valid
  axis : 15 ≤ a
  width : a ≤ m
  start : w.A ≤ (a:ℚ)
  lower : w.c*(a:ℚ) ≤ m
  al : 1/3 ≤ w.alpha
  be : 1/3 ≤ w.beta
  ratioLo : w.alpha*((a:ℚ)+2*m) ≤ m
  ratioHi : (m:ℚ) ≤ w.beta*((a:ℚ)+2*m)
  eta : w.eta=1 ∨ (w.eta=0 ∧ w.beta=1/2)
  group : G=4 ∨ G=5
  groupQ : w.G=(G:ℚ)
  pairQ : w.H=((2*G-2:ℕ):ℚ)
  headQ : w.J=((2*G:ℕ):ℚ)
  packB : w.b=(2:ℚ)/(G-1)
  packC : w.C=(if G=4 then 3 else 4)

theorem estimates {w : Band} {a m G : ℕ} (R : Region w a m G) :
    w.alpha*(a:ℚ)*m+2*w.alpha^2*a ≤ (expected a m:ℚ) ∧
    2*w.alpha*m < avg a m ∧
    avg a m+w.alpha*((a:ℚ)-2) ≤ m ∧
    (m:ℚ)-avg a m < w.beta*a-4*w.alpha*w.beta+1/14 :=
  ratio_estimates _ _ _ _ _ _ (by exact_mod_cast R.axis)
    (by exact_mod_cast R.width) R.al R.be R.ratioLo R.ratioHi
    (frame a m R.axis R.width)

def packing (G c : ℕ) : Pack :=
  if G=4 then pack4 c else pack5 c

theorem packing_ok {G : ℕ} (hG : G=4 ∨ G=5) (c : ℕ) :
    Packed (packing G c) c G := by
  rcases hG with h|h
  · subst G
    exact (pack4_ok c).1
  · subst G
    exact (pack5_ok c).1

theorem packing_zero {G : ℕ} (hG : G=4 ∨ G=5) :
    packing G 0=fun _ => 0 := by
  rcases hG with h|h
  · subst G
    exact pack4_zero
  · subst G
    exact pack5_zero

theorem pack_bound {w : Band} {a m G c : ℕ} (R : Region w a m G)
    (hc : c ≤ m-1) : (weight (packing G c):ℚ) ≤ w.b*m+w.C := by
  have hm : 1 ≤ m := by have H := R.axis; have J := R.width; omega
  rw [R.packB,R.packC]
  rcases R.group with h|h
  · subst G
    have H := (pack4_ok c).2
    have J : 3*weight (pack4 c) ≤ 2*m+9 := by omega
    have J' : 3*(weight (pack4 c):ℚ) ≤ 2*(m:ℚ)+9 := by exact_mod_cast J
    change (weight (pack4 c):ℚ) ≤ 2/(4-1)*(m:ℚ)+(if (4:ℕ)=4 then 3 else 4)
    norm_num
    linarith
  · subst G
    have H := (pack5_ok c).2
    have J : 4*weight (pack5 c) ≤ 2*m+16 := by omega
    have J' : 4*(weight (pack5 c):ℚ) ≤ 2*(m:ℚ)+16 := by exact_mod_cast J
    change (weight (pack5 c):ℚ) ≤ 2/(5-1)*(m:ℚ)+(if (5:ℕ)=4 then 3 else 4)
    norm_num
    linarith

structure PairFacts (a m k B G H : ℕ) : Prop where
  fit : B ≤ k
  own : k ≤ m
  out : B ≤ m
  carrier : (m-k+G)^2-G ≤ expected a m-B-k
  rank : H ≤ m
  closed : closedCost k (m-k) G H (expected a m-B-k)

/-- Derive the exact original closed pair gate, retaining the positive
unused-count term in E. Integer rounding of the strict lower bound
for u is essential here. -/
theorem pair_facts {w : Band} {a m G k B : ℕ}
    (R : Region w a m G)
    (hkl : avg a m-1 < (k:ℚ)) (hku : (k:ℚ) < avg a m+3)
    (hB : (B:ℚ) ≤ w.b*m+w.C) :
    PairFacts a m k B G (2*G-2) := by
  let H := 2*G-2
  obtain ⟨hr,hf,hgap,hup⟩ := estimates R
  have ha : w.A ≤ (a:ℚ) := R.start
  have hal0 : 0 ≤ w.alpha := by linarith [R.al]
  have hp := mul_nonneg hal0 (sub_nonneg.mpr ha)
  have hg : 4 ≤ G ∧ G ≤ 5 := by rcases R.group with h|h <;> omega
  have hH : 6 ≤ H := by dsimp [H]; omega
  have hHq : (6:ℚ) ≤ H := by exact_mod_cast hH
  have hm0 := R.valid.2.2.2.2.2.2.2.1
  -- The eighth conjunct is the strict unused-count margin.
  have hmarg : w.H/2-1 ≤ w.alpha*(w.A-2)-3 := hm0
  rw [R.pairQ] at hmarg
  have hu : w.alpha*((a:ℚ)-2)-3 < (m:ℚ)-k := by linarith only [hgap,hku]
  have hkq : (k:ℚ) ≤ m := by nlinarith only [hp,hmarg,hHq,hu]
  have hk : k ≤ m := by exact_mod_cast hkq
  let u := m-k
  have huc : (u:ℚ)=(m:ℚ)-k := by dsimp [u]; rw [Nat.cast_sub hk]
  have hu0 : 0 ≤ (u:ℚ) := by positivity
  have hual : w.alpha*((a:ℚ)-2)-3 < (u:ℚ) := by rw [huc]; exact hu
  have hub : (u:ℚ) ≤ w.beta*a+w.eta := by
    have hupper : (u:ℚ) < w.beta*a+1-4*w.alpha*w.beta+1/14 := by
      rw [huc]
      linarith only [hup,hkl]
    rcases R.eta with he|⟨he,hbe⟩
    · rw [he]
      have hab := mul_le_mul R.al R.be (by norm_num : (0:ℚ) ≤ 1/3)
        (show 0 ≤ w.alpha by linarith [R.al])
      nlinarith only [hupper,hab]
    · rw [he,hbe]
      rw [hbe] at hupper
      have H' : (2:ℚ)*u < (a:ℚ)+1 := by nlinarith only [hupper,R.al]
      have Hn : 2*u < a+1 := by exact_mod_cast H'
      have Hn' : 2*u ≤ a := by omega
      have Hq : (2:ℚ)*u ≤ a := by exact_mod_cast Hn'
      linarith
  obtain ⟨hfit,hkmin,humin,hwidth,hscalar,hcost,_,_⟩ :=
    gate_bounds w R.valid a m (expected a m) k u B R.start R.lower
      hr (by linarith only [hf,hkl]) hual hu0 hub hB (by linarith only [huc])
  simp only [R.groupQ,R.pairQ,R.headQ] at hscalar hcost hkmin humin hwidth
  have hfitN : B ≤ k := by exact_mod_cast hfit
  have hmin : H+2*G-1 ≤ k := by
    have Hq : (H:ℚ)+2*G-1 ≤ k := by simpa [H] using hkmin
    have HH : 0 < H+2*G := by omega
    exact_mod_cast (show ((H+2*G-1:ℕ):ℚ) ≤ k by
      rw [Nat.cast_sub (by omega : 1 ≤ H+2*G)]
      push_cast
      exact Hq)
  have hH2 : H ≤ 2*u := by
    have Hu : (H:ℚ)/2-1 < (u:ℚ) := by simpa [H] using humin
    rcases R.group with he|he
    · have J : (3:ℚ)-1 < u := by norm_num [H,he] at Hu ⊢; exact Hu
      have Jn : 2 < u := by exact_mod_cast (show (2:ℚ) < u by linarith)
      dsimp [H]
      omega
    · have J : (4:ℚ)-1 < u := by norm_num [H,he] at Hu ⊢; exact Hu
      have Jn : 3 < u := by exact_mod_cast (show (3:ℚ) < u by linarith)
      dsimp [H]
      omega
  let E := expected a m-B-k
  have hEq : (expected a m:ℚ)-B-k ≤ E := by
    have he : expected a m ≤ E+B+k := by dsimp [E]; omega
    have H' : (expected a m:ℚ) ≤ (E:ℚ)+B+k := by exact_mod_cast he
    linarith only [H']
  have hsQ : ((u:ℚ)+G)^2 ≤ (E:ℚ)+G := by linarith only [hscalar,hEq]
  have hsN : (u+G)^2 ≤ E+G := by exact_mod_cast hsQ
  have hclosed : (H:ℤ)*((k:ℤ)+2*u)-(3*(H:ℤ)^2+3)/4 ≤ (E:ℤ) := by
    have hkuN : k+u=m := by dsimp [u]; omega
    have huEq : (k:ℤ)+2*u=(m:ℤ)+u := by
      have J : (k:ℤ)+u=m := by exact_mod_cast hkuN
      omega
    rw [huEq]
    rcases R.group with he|he
    · have hcost' : (6:ℚ)*((m:ℚ)+u) ≤ (E:ℚ)+27 := by
        norm_num [H,he] at hcost
        linarith only [hcost,hEq]
      have J : 6*(m+u) ≤ E+27 := by exact_mod_cast hcost'
      have J' : (6:ℤ)*((m:ℤ)+u) ≤ (E:ℤ)+27 := by exact_mod_cast J
      norm_num [H,he]
      omega
    · have hcost' : (8:ℚ)*((m:ℚ)+u) ≤ (E:ℚ)+48 := by
        norm_num [H,he] at hcost
        linarith only [hcost,hEq]
      have J : 8*(m+u) ≤ E+48 := by exact_mod_cast hcost'
      have J' : (8:ℤ)*((m:ℤ)+u) ≤ (E:ℤ)+48 := by exact_mod_cast J
      norm_num [H,he]
      omega
  exact ⟨hfitN,hk,hfitN.trans hk,by change (u+G)^2-G ≤ E; omega,
    by omega,by omega,by omega,hH2,by omega,hclosed⟩

structure HeadFacts (a m k B J : ℕ) : Prop where
  own_ge : m ≤ k
  own_le : 2*k+3 ≤ 3*m
  total : k+B ≤ expected a m
  out : B ≤ m
  gate : OddCountSchedule.tripleRank m (expected a m-B) J

/-- The stronger head range is proved directly for this fixed
allocation. No separate finite head-gap certificate is needed. -/
theorem head_facts {w : Band} {a m G k B : ℕ}
    (R : Region w a m G)
    (hkl : 3*avg a m/2-1 < (k:ℚ)) (hku : (k:ℚ) ≤ 3*avg a m/2)
    (hB : (B:ℚ) ≤ w.b*m+w.C) :
    HeadFacts a m k B (2*G) := by
  obtain ⟨hr,hf,hgap,_⟩ := estimates R
  have ha : (15:ℚ) ≤ a := by exact_mod_cast R.axis
  have hm : (a:ℚ) ≤ m := by exact_mod_cast R.width
  have hm0 : 0 ≤ (m:ℚ) := by positivity
  have h1 := mul_nonneg (sub_nonneg.mpr R.al) hm0
  have h2 := mul_nonneg (sub_nonneg.mpr R.al) (show 0 ≤ (a:ℚ)-2 by linarith)
  have hklo : (m:ℚ) < (k:ℚ)+1 := by nlinarith only [h1,hf,hkl]
  have hkloN : m < k+1 := by exact_mod_cast hklo
  have hkhi : (2:ℚ)*k+3 ≤ 3*m := by nlinarith only [h2,hgap,hku,ha]
  have hkhiN : 2*k+3 ≤ 3*m := by exact_mod_cast hkhi
  obtain ⟨hc,_,_,_,_,_,_,_,hJ,_,_,ht,h0⟩ := R.valid
  have hmmin := (mul_le_mul_of_nonneg_left R.start hc).trans R.lower
  have hJm := hJ.trans hmmin
  rw [R.headQ] at hJm
  have hJmN : 2*G+3 ≤ m := by exact_mod_cast hJm
  have ht' := affine_nonneg _ _ _ _ _ _ _ (a:ℚ) m ht R.start R.lower
  have h0' := affine_nonneg _ _ _ _ _ _ _ (a:ℚ) m h0 R.start R.lower
  have hR : (4:ℚ)*m-4 ≤ (expected a m:ℚ)-B := by nlinarith only [h0',hr,hB]
  have hTN : 4*m-4 ≤ expected a m-B := by
    have h : (4:ℚ)*m ≤ (expected a m:ℚ)-B+4 := by linarith only [hR]
    have H : 4*m+B ≤ expected a m+4 := by
      exact_mod_cast (show (4:ℚ)*m+B ≤ (expected a m:ℚ)+4 by linarith only [h])
    omega
  have hbudget : (2*w.J+2)*m-w.J^2-2*w.J-2 ≤ 3*((expected a m:ℚ)-B-m) := by
    nlinarith only [ht',hr,hB]
  let J := 2*G
  have hJpos : 0 < J := by dsimp [J]; rcases R.group with h|h <;> omega
  have hj : J+3 ≤ m := hJmN
  have hBq : (B:ℚ) ≤ m := by
    rw [R.packB,R.packC] at hB
    rcases R.group with h|h
    · norm_num [h] at hB
      linarith
    · norm_num [h] at hB
      linarith
  have hBn : B ≤ m := by exact_mod_cast hBq
  let r0 := expected a m-B
  have hR0 : 4*m-4 ≤ r0 := hTN
  have hrB : B ≤ expected a m := by have H := R.axis; have K := R.width; omega
  have hrM : m ≤ r0 := by have H := R.axis; have K := R.width; omega
  have hBudget : TripleLowRankCover.budget m J ≤ 3*(r0-m) := by
    have Hc : (r0:ℚ)=(expected a m:ℚ)-B := by dsimp [r0]; rw [Nat.cast_sub hrB]
    rw [R.headQ,← Hc] at hbudget
    have hh1 : J ≤ 2*m := by omega
    have hh2 : J ≤ 2*(m-1) := by omega
    have hm1 : 1 ≤ m := by omega
    apply max_le
    · have H : (J:ℚ)*(2*m-J)+4 ≤ 3*((r0:ℚ)-m) := by
        have hd : (J:ℚ)+3 ≤ m := by exact_mod_cast hj
        change (2*(J:ℚ)+2)*m-(J:ℚ)^2-2*J-2 ≤ 3*((r0:ℚ)-m) at hbudget
        nlinarith only [hbudget,hd]
      have HH : ((J*(2*m-J)+4:ℕ):ℚ) ≤ ((3*(r0-m):ℕ):ℚ) := by
        push_cast [Nat.cast_sub hh1,Nat.cast_sub hrM]
        exact H
      exact_mod_cast HH
    · have H : (J:ℚ)*(2*((m:ℚ)-1)-J)+2*((m:ℚ)-1) ≤ 3*((r0:ℚ)-m) := by
        change (2*(J:ℚ)+2)*m-(J:ℚ)^2-2*J-2 ≤ 3*((r0:ℚ)-m) at hbudget
        nlinarith only [hbudget]
      have HH : ((J*(2*(m-1)-J)+2*(m-1):ℕ):ℚ) ≤ ((3*(r0-m):ℕ):ℚ) := by
        push_cast [Nat.cast_sub hh2,Nat.cast_sub hm1,Nat.cast_sub hrM]
        exact H
      exact_mod_cast HH
  have hm15 : 15 ≤ m := by have H := R.axis; have K := R.width; omega
  exact ⟨by omega,hkhiN,by omega,hBn,hJpos,by omega,by omega,
    Or.inr (Or.inr ⟨hR0,hBudget⟩)⟩

theorem slack (s m : ℕ) (hs : 1 < s) (hm : 2*s+1 ≤ m) :
    let a := 2*s+1
    let L := 2*m-2
    let r := expected a m
    let v := m*m-r
    a*v ≤ L*r ∧ L*r-a*v < 2*L ∧ (L*r-a*v)%2=v%2 := by
  dsimp only
  obtain ⟨h0,h1,h2⟩ := SquareGroupedArithmetic.slack_bounds (2*s+1) m (by omega) hm
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  change a*v ≤ r*L at h0
  change r*L-a*v < a+L at h1
  change (r*L-a*v)%2=(a*v)%2 at h2
  have ha : a%2=1 := by dsimp [a]; omega
  have H : (a*v)%2=v%2 := by rw [Nat.mul_mod,ha,one_mul,Nat.mod_mod]
  rw [H] at h2
  have hL : a ≤ L := by dsimp [a,L]; omega
  change a*v ≤ L*r ∧ L*r-a*v < 2*L ∧ (L*r-a*v)%2=v%2
  rw [Nat.mul_comm L r]
  exact ⟨h0,by omega,h2⟩

theorem avg_eq (a m : ℕ) (hm : 2 ≤ m) :
    2*((m*m-expected a m:ℕ):ℚ)/((2*m-2:ℕ):ℚ)=avg a m := by
  have hL : ((2*m-2:ℕ):ℚ)=2*((m:ℚ)-1) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2*m)]
    push_cast
    ring
  unfold avg
  rw [hL]
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  field_simp



theorem even (w : Band) (s m G : ℕ) (R : Region w (2*s) m G) :
    BoundedSquare (2*s) m := by
  let q := m-1
  let r := expected (2*s) m
  let v := m*m-r
  let H := 2*G-2
  let P := packing G
  let C := EvenFixedAllocation.countsOf s q r v P
  have ha := R.axis
  have hm := R.width
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨_,_,_,ht,hδ⟩ := EvenFixedAllocation.rank_data s m (by omega) hm
  have hG : 1 ≤ G := by rcases R.group with h|h <;> omega
  have hH : 0 < H := by dsimp [H]; have hg := R.group; omega
  have hneed : 2*G-1 ≤ H+1 := by dsimp [H]; have hg := R.group; omega
  have hP : ∀ c,Packed (P c) c G := packing_ok R.group
  have h0 : P 0=fun _ => 0 := packing_zero R.group
  have hfacts (i : Fin s) (j : ℕ) :
      PairFacts (2*s) m (EvenFixedAllocation.marksAt s q r v i.val)
        (weight (P (EvenFixedAllocation.halfCarry s q v j))) G H := by
    obtain ⟨hl,hh⟩ := EvenFixedAllocation.mark_bounds s q r v i.val hq
      (by dsimp [q]; omega) i.isLt ht hδ
    have hQc : (q:ℚ)=(m:ℚ)-1 := by
      dsimp [q]
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    rw [hQc] at hl hh
    have hB := EvenFixedAllocation.carry_lt s q v j hq
    exact pair_facts R hl hh (pack_bound R (show EvenFixedAllocation.halfCarry s q v j ≤ m-1 from hB.le))
  have hmarks (i : Fin s) : marks C i=EvenFixedAllocation.marksAt s q r v i.val :=
    EvenFixedAllocation.marks_eq s q r v P i (hfacts i i.val).fit
  apply EvenCountSchedule.bounded_of_numeric C m (fun _ => G) (fun _ => G)
    (fun _ => H) (by omega) hm
  · simp_rw [hmarks]
    exact EvenFixedAllocation.sum_marks s q r v (by omega) hq ht
  · intro i
    have F := hfacts i (i.val+1)
    obtain ⟨hB,hS⟩ := EvenFixedAllocation.outgoing_eq s q r v P G hP h0 i
    obtain ⟨hin,hout⟩ := EvenFixedAllocation.boundsOf s q r v P G hG hP i
    have hcarry := EvenFixedAllocation.carry_budget s q r v i.val hq i.isLt ht
    change numeric (EvenFixedAllocation.countsOf s q r v P) m i G G H
    unfold numeric
    simp only [EvenFixedAllocation.marks_eq s q r v P i (hfacts i i.val).fit,hB,
      EvenFixedAllocation.incoming_eq s q r v P G hP,hS]
    have hL : 2*m-2=2*q := by dsimp [q]; omega
    rw [hL]
    exact ⟨F.own,F.out,hin,hout,F.carrier,hcarry,hH,
      F.rank,hneed,Or.inr (Or.inl F.closed)⟩

theorem bounded_restricted_counts {s : ℕ} (hT : RestrictedHead.RestrictedOvermark)
    (C : Counts s) (m : ℕ) (hs : 0 < s) (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (hr : (∑ i,marks C i)=expected (2*s+1) m)
    (G H₀ H : ℕ) (hgap : 2*marks C ⟨0,hs⟩+3 ≤ 3*m)
    (hh : OddCountSchedule.headNumeric C m ⟨0,hs⟩ G H₀)
    (hp : ∀ i : Fin s,0 < i.val → OddCountSchedule.pairNumeric C m i G G H) :
    BoundedSquare (2*s+1) m := by
  classical
  have ht : Nat.card (ScheduleLabelRealization.Points (size C))=expected (2*s+1) m := by
    rw [total_count]
    exact hr
  have hk : 2*EvenScheduleRealization.k (EvenCountSchedule.owner C) (size C) 0+3 ≤ 3*m := by
    have H := (own_counts C ⟨0,hs⟩).1
    change EvenScheduleRealization.k (EvenCountSchedule.owner C) (size C) 0=
      marks C ⟨0,hs⟩ at H
    rw [H]
    exact hgap
  apply OddPairScheduleRealization.bounded_of_head (EvenCountSchedule.owner C)
    (size C) m ha hm ht
    (RestrictedHead.local_head hT (EvenCountSchedule.owner C)
      (size C) m ha hm ht (OddHeadScheduleIntegration.numeric_head C m hs G H₀ hh) hk)
  intro i hi
  exact OddCountSchedule.actual_pair_gate C m i G G H (hp i hi)

theorem odd (hT : RestrictedHead.RestrictedOvermark)
    (w : Band) (s m G : ℕ) (R : Region w (2*s+1) m G) :
    BoundedSquare (2*s+1) m := by
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  let H := 2*G-2
  let J := 2*G
  let P := packing G
  let C := OddFixedAllocation.countsOf s L r v P
  have ha := R.axis
  have hm := R.width
  have hs : 1 < s := by omega
  have hL : 0 < L := by dsimp [L]; omega
  have hLe : L%2=0 := by dsimp [L]; omega
  obtain ⟨ht,hσ,hpar⟩ := slack s m hs hm
  have hG : 1 ≤ G := by rcases R.group with h|h <;> omega
  have hH : 0 < H := by dsimp [H]; have hg := R.group; omega
  have hneed : 2*G-1 ≤ H+1 := by dsimp [H]; have hg := R.group; omega
  have hP : ∀ c,Packed (P c) c G := packing_ok R.group
  have h0 : P 0=fun _ => 0 := packing_zero R.group
  have hweight (j : ℕ) :
      (weight (P (OddFixedAllocation.half s L v j)):ℚ) ≤ w.b*m+w.C := by
    have hh := OddFixedAllocation.half_le s L v j hL hLe
    exact pack_bound R (by change OddFixedAllocation.half s L v j ≤ m-1; dsimp [L] at hh ⊢; omega)
  have havg := avg_eq a m (by omega)
  change 2*(v:ℚ)/L=avg a m at havg
  have hfacts (i : Fin s) (hi : 0 < i.val) (j : ℕ) :
      PairFacts a m (OddFixedAllocation.marksAt s L r v i.val)
        (weight (P (OddFixedAllocation.half s L v j))) G H := by
    obtain ⟨hl,hh⟩ := OddFixedAllocation.pair_mark_bounds s L r v i.val
      hs hL hi i.isLt ht hσ
    rw [havg] at hl hh
    exact pair_facts R hl hh (hweight j)
  have hhead : HeadFacts a m (OddFixedAllocation.marksAt s L r v 0)
      (weight (P (OddFixedAllocation.half s L v 1))) J := by
    obtain ⟨hl,hh⟩ := OddFixedAllocation.head_mark_bounds s L r v hs hL
    have hv : 3*(v:ℚ)/L=3*avg a m/2 := by rw [← havg]; ring
    rw [hv] at hl hh
    exact head_facts R hl hh (hweight 1)
  have hmarks (i : Fin s) : marks C i=OddFixedAllocation.marksAt s L r v i.val := by
    apply OddFixedAllocation.marks_eq
    by_cases hi : i.val=0
    · simp [hi,OddFixedAllocation.half,h0,weight]
    · exact (hfacts i (by omega) i.val).fit
  have htotal : (∑ i,marks C i)=r := by
    simp_rw [hmarks]
    exact OddFixedAllocation.sum_marks s L r v (by omega) hL ht
  have hgap : 2*marks C ⟨0,by omega⟩+3 ≤ 3*m := by
    rw [hmarks]
    exact hhead.own_le
  apply bounded_restricted_counts hT C m (by omega) (by omega)
    hm htotal G J H hgap
  · let i : Fin s := ⟨0,by omega⟩
    obtain ⟨hB,hS⟩ := OddFixedAllocation.outgoing_eq s L r v P G hP h0 i
    obtain ⟨_,hout⟩ := OddFixedAllocation.boundsOf s L r v P G hG hP i
    have hcarry := OddFixedAllocation.transition s L r v 0 hs hL (by omega) ht hLe hpar
    have hcarry' : 3*v ≤ OddFixedAllocation.marksAt s L r v 0*L+
        2*OddFixedAllocation.half s L v 1 := by
      have hzero : OddFixedAllocation.half s L v 0=0 := by simp [OddFixedAllocation.half]
      rw [if_pos rfl,hzero,mul_zero,add_zero,Nat.mul_comm L] at hcarry
      exact hcarry
    change OddCountSchedule.headNumeric (OddFixedAllocation.countsOf s L r v P) m i G J
    have hmark : marks (OddFixedAllocation.countsOf s L r v P) i =
        OddFixedAllocation.marksAt s L r v 0 := hmarks i
    have hb : nextSize (OddFixedAllocation.countsOf s L r v P) i =
        weight (P (OddFixedAllocation.half s L v 1)) := hB
    have hsc : nextCarry (OddFixedAllocation.countsOf s L r v P) i =
        2*OddFixedAllocation.half s L v 1 := hS
    unfold OddCountSchedule.headNumeric
    rw [hmark,hb,hsc]
    exact ⟨hhead.own_ge,by have h := hhead.own_le; omega,hhead.total,hhead.out,
      OddFixedAllocation.head_singleton s L r v (by omega) P h0,hout,
      hcarry',Or.inr ⟨le_rfl,hhead.gate⟩⟩
  · intro i hi
    have F := hfacts i hi (i.val+1)
    obtain ⟨hB,hS⟩ := OddFixedAllocation.outgoing_eq s L r v P G hP h0 i
    obtain ⟨hin,hout⟩ := OddFixedAllocation.boundsOf s L r v P G hG hP i
    have hcarry := OddFixedAllocation.transition s L r v i.val hs hL i.isLt ht hLe hpar
    rw [if_neg (Nat.ne_of_gt hi),Nat.mul_comm L] at hcarry
    change OddCountSchedule.pairNumeric (OddFixedAllocation.countsOf s L r v P) m i G G H
    have hmark : marks (OddFixedAllocation.countsOf s L r v P) i =
        OddFixedAllocation.marksAt s L r v i.val := hmarks i
    unfold OddCountSchedule.pairNumeric
    rw [hmark,hB,hS,OddFixedAllocation.incoming_eq s L r v P G hP i]
    exact ⟨F.own,F.out,hin,hout,F.carrier,hcarry,hH,
      F.rank,hneed,Or.inr (Or.inl F.closed)⟩

theorem bounded (hT : RestrictedHead.RestrictedOvermark)
    (w : Band) (a m G : ℕ) (R : Region w a m G) : BoundedSquare a m := by
  by_cases he : a%2=0
  · obtain ⟨s,rfl⟩ : ∃ s : ℕ,a=2*s := ⟨a/2,by omega⟩
    exact even w s m G R
  · obtain ⟨s,rfl⟩ : ∃ s : ℕ,a=2*s+1 := ⟨a/2,by omega⟩
    exact odd hT w s m G R

theorem region0 (a m : ℕ) (ha : 23 ≤ a) (hm : a ≤ m)
    (hlo : (17/10:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (2/1)*a) :
    Region band0 a m 4 := by
  have haQ : (23:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid0,by omega,hm,haQ,hlo,by norm_num [band0],by norm_num [band0],?_,?_,
    by norm_num [band0],by decide,by norm_num [band0],by norm_num [band0],
    by norm_num [band0],by norm_num [band0],by norm_num [band0]⟩
  · norm_num [band0]
    linarith only [hlo]
  · norm_num [band0]
    linarith only [hup]

theorem region1 (a m : ℕ) (ha : 29 ≤ a) (hm : a ≤ m)
    (hlo : (13/10:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (17/10)*a) :
    Region band1 a m 5 := by
  have haQ : (29:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid1,by omega,hm,haQ,hlo,by norm_num [band1],by norm_num [band1],?_,?_,
    by norm_num [band1],by decide,by norm_num [band1],by norm_num [band1],
    by norm_num [band1],by norm_num [band1],by norm_num [band1]⟩
  · norm_num [band1]
    linarith only [hlo]
  · norm_num [band1]
    linarith only [hup]

theorem region2 (a m : ℕ) (ha : 19 ≤ a) (hm : a ≤ m)
    (hlo : (27/10:ℚ)*a ≤ m) :
    Region band2 a m 4 := by
  have haQ : (19:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid2,by omega,hm,haQ,hlo,by norm_num [band2],by norm_num [band2],?_,?_,
    by norm_num [band2],by decide,by norm_num [band2],by norm_num [band2],
    by norm_num [band2],by norm_num [band2],by norm_num [band2]⟩
  · norm_num [band2]
    linarith only [hlo]
  · norm_num [band2]
    have H : (0:ℚ) ≤ a := by positivity
    linarith only [H]

theorem region3 (a m : ℕ) (ha : 21 ≤ a) (hm : a ≤ m)
    (hlo : (7/4:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (2/1)*a) :
    Region band3 a m 4 := by
  have haQ : (21:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid3,by omega,hm,haQ,hlo,by norm_num [band3],by norm_num [band3],?_,?_,
    by norm_num [band3],by decide,by norm_num [band3],by norm_num [band3],
    by norm_num [band3],by norm_num [band3],by norm_num [band3]⟩
  · norm_num [band3]
    linarith only [hlo]
  · norm_num [band3]
    linarith only [hup]

theorem region4 (a m : ℕ) (ha : 17 ≤ a) (hm : a ≤ m)
    (hlo : (11/2:ℚ)*a ≤ m) :
    Region band4 a m 4 := by
  have haQ : (17:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid4,by omega,hm,haQ,hlo,by norm_num [band4],by norm_num [band4],?_,?_,
    by norm_num [band4],by decide,by norm_num [band4],by norm_num [band4],
    by norm_num [band4],by norm_num [band4],by norm_num [band4]⟩
  · norm_num [band4]
    linarith only [hlo]
  · norm_num [band4]
    have H : (0:ℚ) ≤ a := by positivity
    linarith only [H]

theorem region5 (a m : ℕ) (ha : 30 ≤ a) (hm : a ≤ m)
    (hlo : (23/20:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (13/10)*a) :
    Region band5 a m 5 := by
  have haQ : (30:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid5,by omega,hm,haQ,hlo,by norm_num [band5],by norm_num [band5],?_,?_,
    by norm_num [band5],by decide,by norm_num [band5],by norm_num [band5],
    by norm_num [band5],by norm_num [band5],by norm_num [band5]⟩
  · norm_num [band5]
    linarith only [hlo]
  · norm_num [band5]
    linarith only [hup]

theorem region6 (a m : ℕ) (ha : 28 ≤ a) (hm : a ≤ m)
    (hlo : (7/5:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (17/10)*a) :
    Region band6 a m 5 := by
  have haQ : (28:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid6,by omega,hm,haQ,hlo,by norm_num [band6],by norm_num [band6],?_,?_,
    by norm_num [band6],by decide,by norm_num [band6],by norm_num [band6],
    by norm_num [band6],by norm_num [band6],by norm_num [band6]⟩
  · norm_num [band6]
    linarith only [hlo]
  · norm_num [band6]
    linarith only [hup]

theorem region7 (a m : ℕ) (ha : 27 ≤ a) (hm : a ≤ m)
    (hlo : (31/20:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (17/10)*a) :
    Region band7 a m 5 := by
  have haQ : (27:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid7,by omega,hm,haQ,hlo,by norm_num [band7],by norm_num [band7],?_,?_,
    by norm_num [band7],by decide,by norm_num [band7],by norm_num [band7],
    by norm_num [band7],by norm_num [band7],by norm_num [band7]⟩
  · norm_num [band7]
    linarith only [hlo]
  · norm_num [band7]
    linarith only [hup]

theorem region8 (a m : ℕ) (ha : 20 ≤ a) (hm : a ≤ m)
    (hlo : (11/5:ℚ)*a ≤ m) :
    Region band8 a m 4 := by
  have haQ : (20:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid8,by omega,hm,haQ,hlo,by norm_num [band8],by norm_num [band8],?_,?_,
    by norm_num [band8],by decide,by norm_num [band8],by norm_num [band8],
    by norm_num [band8],by norm_num [band8],by norm_num [band8]⟩
  · norm_num [band8]
    linarith only [hlo]
  · norm_num [band8]
    have H : (0:ℚ) ≤ a := by positivity
    linarith only [H]

theorem region9 (a m : ℕ) (ha : 18 ≤ a) (hm : a ≤ m)
    (hlo : (71/20:ℚ)*a ≤ m) :
    Region band9 a m 4 := by
  have haQ : (18:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid9,by omega,hm,haQ,hlo,by norm_num [band9],by norm_num [band9],?_,?_,
    by norm_num [band9],by decide,by norm_num [band9],by norm_num [band9],
    by norm_num [band9],by norm_num [band9],by norm_num [band9]⟩
  · norm_num [band9]
    linarith only [hlo]
  · norm_num [band9]
    have H : (0:ℚ) ≤ a := by positivity
    linarith only [H]

theorem region10 (a m : ℕ) (ha : 31 ≤ a) (hm : a ≤ m)
    (hlo : (21/20:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (23/20)*a) :
    Region band10 a m 5 := by
  have haQ : (31:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid10,by omega,hm,haQ,hlo,by norm_num [band10],by norm_num [band10],?_,?_,
    by norm_num [band10],by decide,by norm_num [band10],by norm_num [band10],
    by norm_num [band10],by norm_num [band10],by norm_num [band10]⟩
  · norm_num [band10]
    linarith only [hlo]
  · norm_num [band10]
    linarith only [hup]

theorem region11 (a m : ℕ) (ha : 25 ≤ a) (hm : a ≤ m)
    (hlo : (33/20:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (17/10)*a) :
    Region band11 a m 4 := by
  have haQ : (25:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid11,by omega,hm,haQ,hlo,by norm_num [band11],by norm_num [band11],?_,?_,
    by norm_num [band11],by decide,by norm_num [band11],by norm_num [band11],
    by norm_num [band11],by norm_num [band11],by norm_num [band11]⟩
  · norm_num [band11]
    linarith only [hlo]
  · norm_num [band11]
    linarith only [hup]

theorem region12 (a m : ℕ) (ha : 29 ≤ a) (hm : a ≤ m)
    (hlo : (5/4:ℚ)*a ≤ m)
    (hup : (m:ℚ) ≤ (13/10)*a) :
    Region band12 a m 5 := by
  have haQ : (29:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨valid12,by omega,hm,haQ,hlo,by norm_num [band12],by norm_num [band12],?_,?_,
    by norm_num [band12],by decide,by norm_num [band12],by norm_num [band12],
    by norm_num [band12],by norm_num [band12],by norm_num [band12]⟩
  · norm_num [band12]
    linarith only [hlo]
  · norm_num [band12]
    linarith only [hup]

#print axioms ratio_estimates
#print axioms pair_facts
#print axioms head_facts
#print axioms even
#print axioms odd
#print axioms bounded
end ResearchVerification.Friedland.SquareH2.RefinedAllocationBridge
