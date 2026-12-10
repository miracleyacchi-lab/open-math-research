import ResearchVerification.Friedland.SquareH2.OddFixedAllocation
import ResearchVerification.Friedland.SquareH2.EvenAnalyticClosure
import ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration
import ResearchVerification.Friedland.SquareH2.SmallOddGridAnchors

/-! Faithful analytic regimes of odd-axis-complete-rank-strata, §7.
Reuse the existing rational square arithmetic, low-rank budgets and
literal group realization. No new rank construction or finite search. -/
namespace ResearchVerification.Friedland.SquareH2.OddAnalyticClosure

open SquareWidthAnchors EvenCountSchedule
open EvenFixedAllocation (Pack Packed pack4 pack5 pack4_ok pack5_ok pack4_zero pack5_zero weight)
open EvenAnalyticClosure (Frame)
open scoped Nat BigOperators

def avg (a m : ℕ) : ℚ :=
  ((m*m-expected a m:ℕ):ℚ)/((m:ℚ)-1)

theorem frame_of_bounds (a m k : ℕ) (ha : 3≤a) (hm : a≤m)
    (hlo : avg a m-1<(k:ℚ)) (hhi : (k:ℚ)<avg a m+3) :
    Frame ((a:ℚ)/2) m (expected a m) (avg a m) k := by
  let r := expected a m
  let L := 2*m-2
  obtain ⟨hr,hl,hh⟩ := SquareGroupedArithmetic.rounding_bounds a m ha hm
  change r≤m*m at hr
  change a*m*m≤(a+L)*r at hl
  change (a+L)*r<a*m*m+(a+L) at hh
  have hl' : (a:ℚ)*m*m≤((a:ℚ)+L)*r := by exact_mod_cast hl
  have hh' : ((a:ℚ)+L)*r<(a:ℚ)*m*m+((a:ℚ)+L) := by exact_mod_cast hh
  have hL : (L:ℚ)=2*(m:ℚ)-2 := by
    dsimp [L]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    ring
  rw [hL] at hl' hh'
  refine ⟨by linarith,by linarith,?_,hlo,hhi⟩
  unfold avg
  rw [div_mul_cancel₀ _ (by have H : (1:ℚ)<m := by exact_mod_cast (show 1<m by omega); linarith)]
  rw [Nat.cast_sub hr,Nat.cast_mul]

/-- A frame with its count equal to the average itself, used at the
three-dimensional head. The rank and average data are identical. -/
theorem base_frame (a m : ℕ) (ha : 3≤a) (hm : a≤m) :
    Frame ((a:ℚ)/2) m (expected a m) (avg a m) (avg a m) := by
  let r := expected a m
  let L := 2*m-2
  obtain ⟨hr,hl,hh⟩ := SquareGroupedArithmetic.rounding_bounds a m ha hm
  change r≤m*m at hr
  change a*m*m≤(a+L)*r at hl
  change (a+L)*r<a*m*m+(a+L) at hh
  have hl' : (a:ℚ)*m*m≤((a:ℚ)+L)*r := by exact_mod_cast hl
  have hh' : ((a:ℚ)+L)*r<(a:ℚ)*m*m+((a:ℚ)+L) := by exact_mod_cast hh
  have hL : (L:ℚ)=2*(m:ℚ)-2 := by
    dsimp [L]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    ring
  rw [hL] at hl' hh'
  refine ⟨by linarith,by linarith,?_,by linarith,by linarith⟩
  unfold avg
  rw [div_mul_cancel₀ _ (by have H : (1:ℚ)<m := by exact_mod_cast (show 1<m by omega); linarith)]
  rw [Nat.cast_sub hr,Nat.cast_mul]

section Rational
variable {s m r f k : ℚ}

/-- The identical paper upper bound is valid at s=39/2 as well. -/
theorem near_upper_odd (hs : 19≤s) (hm : 2*s≤m) (hM : m<4*s)
    (hprod : (m-k)*(s+m-1)*(m-1)<s*m*m) : m-k≤4*s/5+3/5 := by
  have hq : 0<m-1 := by linarith
  have hD : 0<s+m-1 := by linarith
  have hA : 0<2*s-1 := by linarith
  have hB : 0<5*s-1 := by linarith
  have hm0 : 0≤m := by linarith
  have hratio₁ : m/(m-1)≤(2*s)/(2*s-1) := by
    apply (div_le_div_iff₀ hq hA).mpr
    nlinarith only [hm]
  have hprod₂ := mul_nonneg (show 0≤s-1 by linarith) (show 0≤4*s-m by linarith)
  have hratio₂ : m/(s+m-1)≤(4*s)/(5*s-1) := by
    apply (div_le_div_iff₀ hD hB).mpr
    nlinarith only [hprod₂]
  have hratio := mul_le_mul hratio₁ hratio₂ (div_nonneg hm0 hD.le)
    (div_nonneg (by linarith : 0≤2*s) hA.le)
  have hratio' := mul_le_mul_of_nonneg_left hratio (show 0≤s by linarith)
  have h₀ : m-k<s*(m/(m-1))*(m/(s+m-1)) := by
    apply (mul_lt_mul_right hD).mp
    apply (mul_lt_mul_right hq).mp
    have he : (s*(m/(m-1))*(m/(s+m-1)))*(s+m-1)*(m-1)=s*m*m := by
      field_simp [ne_of_gt hq,ne_of_gt hD] <;> ring
    rw [he]
    exact hprod
  have h₁ : s*((2*s)/(2*s-1))*((4*s)/(5*s-1))≤4*s/5+3/5 := by
    have hpos : 0<(2*s-1)*(5*s-1) := mul_pos hA hB
    apply (mul_le_mul_right hpos).mp
    have he : s*((2*s)/(2*s-1))*((4*s)/(5*s-1))*((2*s-1)*(5*s-1))=8*s^3 := by
      field_simp [ne_of_gt hA,ne_of_gt hB] <;> ring
    rw [he]
    have H := mul_nonneg (show 0≤s by linarith) (show 0≤2*s-17 by linarith)
    nlinarith only [H]
  have h₂ : s*(m/(m-1))*(m/(s+m-1))≤s*((2*s)/(2*s-1))*((4*s)/(5*s-1)) := by
    simpa only [mul_assoc] using hratio'
  exact le_of_lt (h₀.trans_le (h₂.trans h₁))


theorem average_gap (F : Frame s m r f k) (hs : 1≤s) (hm : 2*s≤m)
    (hM : 2≤m) : f+2*(s-1)/3≤m := by
  have hD : 0<s+m-1 := by linarith
  have hf := EvenAnalyticClosure.average_upper F hM
  have h₀ : (2/3:ℚ)*(s+m-1)≤m := by linarith
  have h₁ := mul_le_mul_of_nonneg_right h₀ (show 0≤s-1 by linarith)
  apply (mul_le_mul_right hD).mp
  nlinarith only [hf,h₁]

theorem common_lower (F : Frame s m r f k) (hs : 1≤s)
    (hm : 2*s≤m) (hM : 39≤m) : 2*m/3<f ∧ 2*s*m/3≤r := by
  have H := mul_nonneg (show 0≤m-6 by linarith) (show 0≤m by linarith)
  have hf := EvenAnalyticClosure.average_lower F (2/3) (by linarith) (by linarith)
    (by linarith) (by nlinarith only [H,hm,hM])
  have hr := EvenAnalyticClosure.rank_lower F (2/3) (by linarith) (by linarith) (by linarith)
  constructor <;> linarith

theorem far_lower (F : Frame s m r f k) (hs : 1≤s)
    (hm : 4*s≤m) (hM : 54≤m) : 4*m/5<f ∧ 4*s*m/5≤r := by
  have H := mul_nonneg (show 0≤m-6 by linarith) (show 0≤m by linarith)
  have hf := EvenAnalyticClosure.average_lower F (4/5) (by linarith) (by linarith)
    (by linarith) (by nlinarith only [H,hm,hM])
  have hr := EvenAnalyticClosure.rank_lower F (4/5) (by linarith) (by linarith) (by linarith)
  constructor <;> linarith

end Rational

structure PairFacts (a m k B G H : ℕ) : Prop where
  fit : B≤k
  own : k≤m
  out : B≤m
  carrier : (m-k+G)^2-G≤expected a m-B-k
  rank : H≤m
  closed : closedCost k (m-k) G H (expected a m-B-k)

theorem facts_of_bounds (a m k B G H C : ℕ)
    (hG : 1≤G) (hk : k≤m) (hB : B≤k)
    (hH : H≤m) (hkH : H≤k) (huH : H≤2*(m-k))
    (hgap : 2*G-1≤k-H)
    (hC : ((3*(H:ℤ)^2+3)/4)=(C:ℤ))
    (hcarrier : (((m-k:ℕ):ℚ)+G)^2≤((expected a m-B-k:ℕ):ℚ)+G)
    (hcost : (H:ℚ)*((m:ℚ)+((m-k:ℕ):ℚ))≤((expected a m-B-k:ℕ):ℚ)+C) :
    PairFacts a m k B G H := by
  have hc : (m-k+G)^2≤expected a m-B-k+G := by exact_mod_cast hcarrier
  have hc' : H*(m+(m-k))≤expected a m-B-k+C := by exact_mod_cast hcost
  have he : k+2*(m-k)=m+(m-k) := by omega
  have he' : (k:ℤ)+2*((m-k:ℕ):ℤ)=(m:ℤ)+((m-k:ℕ):ℤ) := by exact_mod_cast he
  refine ⟨hB,hk,hB.trans hk,by omega,hH,hG,hkH,huH,hgap,?_⟩
  rw [hC,he']
  have HH : (H:ℤ)*((m:ℤ)+((m-k:ℕ):ℤ))≤
      ((expected a m-B-k:ℕ):ℤ)+(C:ℤ) := by exact_mod_cast hc'
  omega

theorem far_pair (a m k B : ℕ) (ha : 27≤a) (ho : a%2=1) (hm : 2*a≤m)
    (F : Frame ((a:ℚ)/2) m (expected a m) (avg a m) k)
    (hB : (B:ℚ)≤2*(m:ℚ)/3+3) : PairFacts a m k B 4 7 := by
  have ha' : (27:ℚ)≤a := by exact_mod_cast ha
  have hm' : 2*(a:ℚ)≤m := by exact_mod_cast hm
  have h54 : (54:ℚ)≤m := by linarith
  obtain ⟨hf,hr⟩ := far_lower F (by linarith) (by linarith) h54
  obtain ⟨hu0,hup⟩ := EvenAnalyticClosure.unused_bounds F (by linarith) (by linarith)
  have hk' : (k:ℚ)≤m := by linarith
  have hk : k≤m := by exact_mod_cast hk'
  let u := m-k
  have hu : (u:ℚ)=(m:ℚ)-k := by dsimp [u]; rw [Nat.cast_sub hk]
  have huf : (u:ℚ)≤(a:ℚ)/2 := by
    rw [hu]
    exact EvenAnalyticClosure.far_upper (by linarith) (by linarith) hup
  have hn : 2*u≤a := by
    have H : (2:ℚ)*u≤a := by linarith
    exact_mod_cast H
  have hna : 2*u≤a-1 := by omega
  have hua : (u:ℚ)≤((a:ℚ)-1)/2 := by
    have H : (2:ℚ)*u≤a-1 := by
      have H' : (2:ℚ)*u≤((a-1:ℕ):ℚ) := by exact_mod_cast hna
      rw [Nat.cast_sub (by omega : 1≤a),Nat.cast_one] at H'
      exact H'
    linarith
  have hfit' : (B:ℚ)≤k := by linarith [F.lower]
  have hfit : B≤k := by exact_mod_cast hfit'
  let E := expected a m-B-k
  have hE₀ : expected a m≤E+B+k := by dsimp [E]; omega
  have hE₁ : (expected a m:ℚ)≤(E:ℚ)+B+k := by exact_mod_cast hE₀
  have hE : (2*(a:ℚ)/5-5/3)*m-3≤E := by linarith
  obtain ⟨hc,hcost⟩ := SquareGroupedArithmetic.odd_far_pair (a:ℚ) m u E
    ha' hm' (by positivity) hua hE
  have hk14' : (14:ℚ)≤k := by linarith [F.lower]
  have hk14 : 14≤k := by exact_mod_cast hk14'
  have hu4' : (4:ℚ)≤u := by rw [hu]; linarith
  have hu4 : 4≤u := by exact_mod_cast hu4'
  apply facts_of_bounds a m k B 4 7 37 (by decide) hk hfit
    (by omega) (by omega) (by change 7≤2*u; omega) (by omega) (by decide)
  · change ((u:ℚ)+4)^2≤(E:ℚ)+4
    linarith
  · change (7:ℚ)*((m:ℚ)+u)≤(E:ℚ)+37
    linarith

theorem near_pair (a m k B : ℕ) (ha : 39≤a) (hm : a≤m) (hM : m<2*a)
    (F : Frame ((a:ℚ)/2) m (expected a m) (avg a m) k)
    (hB : (B:ℚ)≤(m:ℚ)/2+4) : PairFacts a m k B 5 9 := by
  have ha' : (39:ℚ)≤a := by exact_mod_cast ha
  have hm' : (a:ℚ)≤m := by exact_mod_cast hm
  have hM' : (m:ℚ)<2*a := by exact_mod_cast hM
  have h39 : (39:ℚ)≤m := by linarith
  obtain ⟨hf,hr⟩ := common_lower F (by linarith) (by linarith) h39
  obtain ⟨hu0,hup⟩ := EvenAnalyticClosure.unused_bounds F (by linarith) (by linarith)
  have hk' : (k:ℚ)≤m := by linarith
  have hk : k≤m := by exact_mod_cast hk'
  let u := m-k
  have hu : (u:ℚ)=(m:ℚ)-k := by dsimp [u]; rw [Nat.cast_sub hk]
  have hua : (u:ℚ)≤2*(a:ℚ)/5+3/5 := by
    rw [hu]
    have H := near_upper_odd (s:=(a:ℚ)/2) (m:=(m:ℚ)) (k:=(k:ℚ))
      (by linarith) (by linarith) (by linarith) hup
    linarith
  have hfit' : (B:ℚ)≤k := by linarith [F.lower]
  have hfit : B≤k := by exact_mod_cast hfit'
  let E := expected a m-B-k
  have hE₀ : expected a m≤E+B+k := by dsimp [E]; omega
  have hE₁ : (expected a m:ℚ)≤(E:ℚ)+B+k := by exact_mod_cast hE₀
  have hE : ((a:ℚ)/3-3/2)*m-4≤E := by linarith
  obtain ⟨hc,hcost⟩ := SquareGroupedArithmetic.odd_near_pair (a:ℚ) m u E
    ha' hm' (by positivity) hua hE
  have hk18' : (18:ℚ)≤k := by linarith [F.lower]
  have hk18 : 18≤k := by exact_mod_cast hk18'
  have hu5' : (5:ℚ)≤u := by rw [hu]; linarith
  have hu5 : 5≤u := by exact_mod_cast hu5'
  apply facts_of_bounds a m k B 5 9 61 (by decide) hk hfit
    (by omega) (by omega) (by change 9≤2*u; omega) (by omega) (by decide)
  · change ((u:ℚ)+5)^2≤(E:ℚ)+5
    linarith
  · change (9:ℚ)*((m:ℚ)+u)≤(E:ℚ)+61
    linarith

structure HeadFacts (a m k B H : ℕ) : Prop where
  own_ge : m≤k
  own_le : 2*k≤3*m-2
  total : k+B≤expected a m
  out : B≤m
  gate : OddCountSchedule.tripleRank m (expected a m-B) H

theorem head_of_rank (a m k B H : ℕ) (ha : 27≤a) (hm : a≤m)
    (F : Frame ((a:ℚ)/2) m (expected a m) (avg a m) (avg a m))
    (hf : 2*(m:ℚ)/3<avg a m)
    (hkl : 3*avg a m/2-1<(k:ℚ)) (hku : (k:ℚ)≤3*avg a m/2)
    (hB : B≤m) (hrank : OddCountSchedule.tripleRank m (expected a m-B) H) :
    HeadFacts a m k B H := by
  have ha' : (27:ℚ)≤a := by exact_mod_cast ha
  have hm' : (a:ℚ)≤m := by exact_mod_cast hm
  have hgap := average_gap F (by linarith) (by linarith) (by linarith)
  have hlo' : (m:ℚ)<(k:ℚ)+1 := by linarith
  have hlo : m<k+1 := by exact_mod_cast hlo'
  have hhi' : (2:ℚ)*k+2≤3*(m:ℚ) := by linarith
  have hhi : 2*k+2≤3*m := by exact_mod_cast hhi'
  have hb : 3*m+2≤expected a m-B := hrank.2.2.1
  refine ⟨by omega,by omega,by omega,hB,hrank⟩

theorem far_head (a m k B : ℕ) (ha : 27≤a) (hm : 2*a≤m)
    (hkl : 3*avg a m/2-1<(k:ℚ)) (hku : (k:ℚ)≤3*avg a m/2)
    (hB : (B:ℚ)≤2*(m:ℚ)/3+3) : HeadFacts a m k B 8 := by
  have ha' : (27:ℚ)≤a := by exact_mod_cast ha
  have hm' : 2*(a:ℚ)≤m := by exact_mod_cast hm
  have h54 : (54:ℚ)≤m := by linarith
  have F := base_frame a m (by omega) (by omega)
  obtain ⟨hf,hr⟩ := far_lower F (by linarith) (by linarith) h54
  have hBm' : (B:ℚ)≤m := by linarith
  have hBm : B≤m := by exact_mod_cast hBm'
  let R := expected a m-B
  have hR₀ : expected a m≤R+B := by dsimp [R]; omega
  have hR₁ : (expected a m:ℚ)≤(R:ℚ)+B := by exact_mod_cast hR₀
  have hR : 2*(a:ℚ)*m/5-2*(m:ℚ)/3-3≤R := by linarith
  obtain ⟨h0,h1⟩ := SquareGroupedArithmetic.odd_far_triple (a:ℚ) m R ha' hm' hR
  have hh0 : 3*m+2≤R := by exact_mod_cast h0
  have hbudget : TripleLowRankCover.budget m 8=18*m-82 := by
    unfold TripleLowRankCover.budget
    omega
  have hh1 : 18*m-82≤2*(R-m) := by
    have h : (18*(m:ℚ)-82)≤2*((R:ℚ)-m) := h1
    have h' : (18:ℚ)*m≤2*((R:ℚ)-m)+82 := by linarith
    have hn : 18*m+2*m≤2*R+82 := by
      have H : (18:ℚ)*m+2*m≤2*(R:ℚ)+82 := by linarith
      exact_mod_cast H
    omega
  apply head_of_rank a m k B 8 ha (by omega) F (by linarith) hkl hku hBm
  exact ⟨by decide,by omega,hh0,Or.inr (Or.inl (by rw [hbudget]; exact hh1))⟩

theorem near_head (a m k B : ℕ) (ha : 39≤a) (hm : a≤m)
    (hkl : 3*avg a m/2-1<(k:ℚ)) (hku : (k:ℚ)≤3*avg a m/2)
    (hB : (B:ℚ)≤(m:ℚ)/2+4) : HeadFacts a m k B 10 := by
  have ha' : (39:ℚ)≤a := by exact_mod_cast ha
  have hm' : (a:ℚ)≤m := by exact_mod_cast hm
  have h39 : (39:ℚ)≤m := by linarith
  have F := base_frame a m (by omega) hm
  obtain ⟨hf,hr⟩ := common_lower F (by linarith) (by linarith) h39
  have hBm' : (B:ℚ)≤m := by linarith
  have hBm : B≤m := by exact_mod_cast hBm'
  let R := expected a m-B
  have hR₀ : expected a m≤R+B := by dsimp [R]; omega
  have hR₁ : (expected a m:ℚ)≤(R:ℚ)+B := by exact_mod_cast hR₀
  have hR : (a:ℚ)*m/3-(m:ℚ)/2-4≤R := by linarith
  obtain ⟨h0,h1⟩ := SquareGroupedArithmetic.odd_near_triple (a:ℚ) m R ha' hm' hR
  have hh0 : 3*m+2≤R := by exact_mod_cast h0
  have hbudget : TripleLowRankCover.budget m 10=22*m-122 := by
    unfold TripleLowRankCover.budget
    omega
  have hh1 : 22*m-122≤2*(R-m) := by
    have H : (22:ℚ)*m+2*m≤2*(R:ℚ)+122 := by linarith
    have hn : 22*m+2*m≤2*R+122 := by exact_mod_cast H
    omega
  apply head_of_rank a m k B 10 (by omega) hm F hf hkl hku hBm
  exact ⟨by decide,by omega,hh0,Or.inr (Or.inl (by rw [hbudget]; exact hh1))⟩

/-- The original prefix carries, before and after the parity unit. -/
theorem slack (s m : ℕ) (hs : 1<s) (hm : 2*s+1≤m) :
    let a := 2*s+1
    let L := 2*m-2
    let r := expected a m
    let v := m*m-r
    a*v≤L*r ∧ L*r-a*v<2*L ∧ (L*r-a*v)%2=v%2 := by
  dsimp only
  obtain ⟨h0,h1,h2⟩ := SquareGroupedArithmetic.slack_bounds (2*s+1) m (by omega) hm
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  change a*v≤r*L at h0
  change r*L-a*v<a+L at h1
  change (r*L-a*v)%2=(a*v)%2 at h2
  have ha : a%2=1 := by dsimp [a]; omega
  have H : (a*v)%2=v%2 := by rw [Nat.mul_mod,ha,one_mul,Nat.mod_mod]
  rw [H] at h2
  have hL : a≤L := by dsimp [a,L]; omega
  change a*v≤L*r ∧ L*r-a*v<2*L ∧ (L*r-a*v)%2=v%2
  rw [Nat.mul_comm L r]
  exact ⟨h0,by omega,h2⟩

theorem avg_eq (a m : ℕ) (hm : 2≤m) :
    2*((m*m-expected a m:ℕ):ℚ)/((2*m-2:ℕ):ℚ)=avg a m := by
  have hL : ((2*m-2:ℕ):ℚ)=2*((m:ℚ)-1) := by
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    ring
  unfold avg
  rw [hL]
  have hm' : (2:ℚ)≤m := by exact_mod_cast hm
  field_simp
  <;> ring

theorem pair_frame (s m i : ℕ) (hs : 1<s) (hm : 2*s+1≤m)
    (hi : 0<i) (hi' : i<s) :
    let a := 2*s+1
    let L := 2*m-2
    let r := expected a m
    let v := m*m-r
    Frame ((a:ℚ)/2) m r (avg a m) (OddFixedAllocation.marksAt s L r v i) := by
  dsimp only
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  obtain ⟨ht,hσ,_⟩ := slack s m hs hm
  have hL : 0<L := by dsimp [L]; omega
  obtain ⟨hlo,hhi⟩ := OddFixedAllocation.pair_mark_bounds s L r v i hs hL hi hi' ht hσ
  have h := avg_eq a m (by omega)
  change 2*(v:ℚ)/L=avg a m at h
  rw [h] at hlo hhi
  exact frame_of_bounds a m _ (by omega) hm hlo hhi

theorem head_bounds (s m : ℕ) (hs : 1<s) (hm : 2*s+1≤m) :
    let a := 2*s+1
    let L := 2*m-2
    let r := expected a m
    let v := m*m-r
    3*avg a m/2-1<(OddFixedAllocation.marksAt s L r v 0:ℚ) ∧
      (OddFixedAllocation.marksAt s L r v 0:ℚ)≤3*avg a m/2 := by
  dsimp only
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  have hL : 0<L := by dsimp [L]; omega
  obtain ⟨hl,hh⟩ := OddFixedAllocation.head_mark_bounds s L r v hs hL
  have h := avg_eq a m (by omega)
  change 2*(v:ℚ)/L=avg a m at h
  have h' : 3*(v:ℚ)/L=3*avg a m/2 := by
    rw [← h]
    ring
  rw [h'] at hl hh
  exact ⟨hl,hh⟩

/-- Assemble the exact same symbolic counts with the analytic head
and pair inequalities. All local matrices use the original shared factors. -/
theorem bounded_of_fixed (s m G H₀ H : ℕ) (hs : 1<s) (ha : 8≤2*s+1)
    (hm : 2*s+1≤m) (hG : 1≤G) (hH : 0<H) (hneed : 2*G-1≤H+1)
    (hneed₀ : 2*G≤H₀) (P : ℕ→Pack) (hP : ∀ c,Packed (P c) c G)
    (h0 : P 0=fun _=>0)
    (hh : let a := 2*s+1
      let L := 2*m-2
      let r := expected a m
      let v := m*m-r
      HeadFacts a m (OddFixedAllocation.marksAt s L r v 0)
        (weight (P (OddFixedAllocation.half s L v 1))) H₀)
    (hp : let a := 2*s+1
      let L := 2*m-2
      let r := expected a m
      let v := m*m-r
      ∀ i : Fin s,0<i.val → ∀ j : ℕ,
        PairFacts a m (OddFixedAllocation.marksAt s L r v i.val)
          (weight (P (OddFixedAllocation.half s L v j))) G H) :
    BoundedSquare (2*s+1) m := by
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  let C := OddFixedAllocation.countsOf s L r v P
  obtain ⟨ht,_,hpar⟩ := slack s m hs hm
  have hL : 0<L := by dsimp [L]; omega
  have hLe : L%2=0 := by dsimp [L]; omega
  have hmarks (i : Fin s) : marks C i=OddFixedAllocation.marksAt s L r v i.val := by
    apply OddFixedAllocation.marks_eq
    by_cases hi : i.val=0
    · simp [hi,OddFixedAllocation.half,h0,weight]
    · exact (hp i (by omega) i.val).fit
  have htotal : (∑ i,marks C i)=r := by
    simp_rw [hmarks]
    exact OddFixedAllocation.sum_marks s L r v (by omega) hL ht
  apply OddFixedAllocation.bounded_of_counts SatelliteRawIntegration.normalized_overmark C m
    (by omega) ha hm htotal G H₀ H
  · let i : Fin s := ⟨0,by omega⟩
    obtain ⟨hB,hS⟩ := OddFixedAllocation.outgoing_eq s L r v P G hP h0 i
    obtain ⟨_,hout⟩ := OddFixedAllocation.boundsOf s L r v P G hG hP i
    have hcarry := OddFixedAllocation.transition s L r v 0 hs hL (by omega) ht hLe hpar
    have hcarry' : 3*v≤OddFixedAllocation.marksAt s L r v 0*L+
        2*OddFixedAllocation.half s L v 1 := by
      simp only [if_true,OddFixedAllocation.half,lt_irrefl,false_and,if_false,mul_zero,add_zero] at hcarry
      simpa only [Nat.mul_comm L] using hcarry
    change OddCountSchedule.headNumeric C m i G H₀
    unfold OddCountSchedule.headNumeric
    simp only [hmarks i,hB,hS]
    refine ⟨hh.own_ge,hh.own_le,hh.total,hh.out,
      OddFixedAllocation.head_singleton s L r v (by omega) P h0,hout,?_,?_⟩
    · exact hcarry'
    · exact Or.inr ⟨hneed₀,hh.gate⟩
  · intro i hi
    have F := hp i hi (i.val+1)
    obtain ⟨hB,hS⟩ := OddFixedAllocation.outgoing_eq s L r v P G hP h0 i
    obtain ⟨hin,hout⟩ := OddFixedAllocation.boundsOf s L r v P G hG hP i
    have hcarry := OddFixedAllocation.transition s L r v i.val hs hL i.isLt ht hLe hpar
    rw [if_neg (Nat.ne_of_gt hi),Nat.mul_comm L] at hcarry
    change OddCountSchedule.pairNumeric C m i G G H
    unfold OddCountSchedule.pairNumeric
    simp only [hmarks i,hB,hS,OddFixedAllocation.incoming_eq s L r v P G hP]
    exact ⟨F.own,F.out,hin,hout,F.carrier,hcarry,hH,F.rank,hneed,Or.inr (Or.inl F.closed)⟩

theorem far (a m : ℕ) (ha : 27≤a) (ho : a%2=1) (hm : 2*a≤m) :
    BoundedSquare a m := by
  obtain ⟨s,rfl⟩ : ∃ s : ℕ,a=2*s+1 := ⟨a/2,by omega⟩
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  have hweight (j : ℕ) : (weight (pack4 (OddFixedAllocation.half s L v j)):ℚ)≤2*(m:ℚ)/3+3 := by
    have hh := OddFixedAllocation.half_le s L v j (by dsimp [L]; omega) (by dsimp [L]; omega)
    have hw := (pack4_ok (OddFixedAllocation.half s L v j)).2
    have H : 3*weight (pack4 (OddFixedAllocation.half s L v j))≤2*m+9 := by
      dsimp [L] at hh
      omega
    have H' : 3*(weight (pack4 (OddFixedAllocation.half s L v j)):ℚ)≤2*(m:ℚ)+9 := by exact_mod_cast H
    linarith
  apply bounded_of_fixed s m 4 8 7 (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) pack4 (fun c=>(pack4_ok c).1) pack4_zero
  · obtain ⟨hl,hh⟩ := head_bounds s m (by omega) (by omega)
    exact far_head a m _ _ ha hm hl hh (hweight 1)
  · intro i hi j
    exact far_pair a m _ _ ha (by omega) hm
      (pair_frame s m i.val (by omega) (by omega) hi i.isLt) (hweight j)

theorem near (a m : ℕ) (ha : 39≤a) (ho : a%2=1) (hm : a≤m) (hM : m<2*a) :
    BoundedSquare a m := by
  obtain ⟨s,rfl⟩ : ∃ s : ℕ,a=2*s+1 := ⟨a/2,by omega⟩
  let a := 2*s+1
  let L := 2*m-2
  let r := expected a m
  let v := m*m-r
  have hweight (j : ℕ) : (weight (pack5 (OddFixedAllocation.half s L v j)):ℚ)≤(m:ℚ)/2+4 := by
    have hh := OddFixedAllocation.half_le s L v j (by dsimp [L]; omega) (by dsimp [L]; omega)
    have hw := (pack5_ok (OddFixedAllocation.half s L v j)).2
    have H : 4*weight (pack5 (OddFixedAllocation.half s L v j))≤2*m+16 := by
      dsimp [L] at hh
      omega
    have H' : 4*(weight (pack5 (OddFixedAllocation.half s L v j)):ℚ)≤2*(m:ℚ)+16 := by exact_mod_cast H
    linarith
  apply bounded_of_fixed s m 5 10 9 (by omega) (by omega) hm
    (by decide) (by decide) (by decide) (by decide) pack5 (fun c=>(pack5_ok c).1) pack5_zero
  · obtain ⟨hl,hh⟩ := head_bounds s m (by omega) hm
    exact near_head a m _ _ ha hm hl hh (hweight 1)
  · intro i hi j
    exact near_pair a m _ _ ha hm hM
      (pair_frame s m i.val (by omega) hm hi i.isLt) (hweight j)

/-- Remove the two infinite odd-range premises from the exact endpoint.
The retained finite exceptions and small-axis certificates remain. -/
theorem exact_of_finite_remaining (hs : SmallOddGridAnchors.RemainingSeeds)
    (he : OddFiniteIntegration.LiteralExceptions) : H2AnchorEquivalence.H2Exact :=
  SmallOddGridAnchors.exact_of_remaining hs he far near

#print axioms pair_frame
#print axioms far
#print axioms near
#print axioms exact_of_finite_remaining

end ResearchVerification.Friedland.SquareH2.OddAnalyticClosure
