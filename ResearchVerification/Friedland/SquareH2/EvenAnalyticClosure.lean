import ResearchVerification.Friedland.SquareH2.EvenFixedAllocation
import ResearchVerification.Friedland.SquareH2.EvenAnchorIntegration

/-! Exact original analytic regimes A/B of even-grouped-closure.
The floor schedule and group labels are those of EvenFixedAllocation.
The rational inequalities below discharge the existing two gates.
No additional geometric hypothesis is introduced. -/

namespace ResearchVerification.Friedland.SquareH2.EvenAnalyticClosure

open SquareWidthAnchors EvenCountSchedule EvenFixedAllocation
open scoped Nat BigOperators

structure Frame (s m r f k : ℚ) : Prop where
  lo : s*m*m≤(s+m-1)*r
  hi : (s+m-1)*r<s*m*m+(s+m-1)
  avg : f*(m-1)=m*m-r
  lower : f-1<k
  upper : k<f+3

theorem frame (s m i : ℕ) (hs : 11≤s) (hm : 2*s≤m) (hi : i<s) :
    let q := m-1
    let r := expected (2*s) m
    let v := m*m-r
    let k := marksAt s q r v i
    Frame (s:ℚ) (m:ℚ) (r:ℚ) ((v:ℚ)/q) (k:ℚ) := by
  dsimp only
  let q := m-1
  let r := expected (2*s) m
  let v := m*m-r
  let k := marksAt s q r v i
  obtain ⟨hr,hlo,hhi,ht,hδ⟩ := rank_data s m (by omega) hm
  change r≤m*m at hr
  change s*m*m≤(s+q)*r at hlo
  change (s+q)*r<s*m*m+(s+q) at hhi
  change s*v≤q*r at ht
  change q*r-s*v<s+q at hδ
  have hq : 0<q := by dsimp [q]; omega
  have hsq : s≤q := by dsimp [q]; omega
  obtain ⟨hkl,hku⟩ := mark_bounds s q r v i hq hsq hi ht hδ
  have hQ : (q:ℚ)=(m:ℚ)-1 := by
    dsimp [q]
    rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
  have hV : (v:ℚ)=(m:ℚ)*m-r := by
    dsimp [v]
    rw [Nat.cast_sub hr,Nat.cast_mul]
  have hl : (s:ℚ)*m*m≤((s:ℚ)+q)*r := by exact_mod_cast hlo
  have hh : ((s:ℚ)+q)*r<(s:ℚ)*m*m+((s:ℚ)+q) := by exact_mod_cast hhi
  rw [hQ,← add_sub_assoc] at hl hh
  refine ⟨hl,hh,?_,hkl,hku⟩
  rw [← hQ,← hV]
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hq))

section Rational

variable {s m r f k : ℚ}

theorem average_upper (F : Frame s m r f k) (hm : 2≤m) :
    f*(s+m-1)≤m*m := by
  have hq : 0<m-1 := by linarith
  apply (mul_le_mul_right hq).mp
  calc
    f*(s+m-1)*(m-1)=(s+m-1)*(m*m-r) := by
      rw [show f*(s+m-1)*(m-1)=(s+m-1)*(f*(m-1)) by ring,F.avg]
    _ ≤ m*m*(m-1) := by nlinarith only [F.lo]

theorem average_lower (F : Frame s m r f k) (c : ℚ) (hm : 2≤m) (hs : 0≤s)
    (hd : c*(s+m-1)≤m-c) (hmargin : s+m-1<(m-1)*c*m) :
    c*m<f := by
  have hq : 0<m-1 := by linarith
  have hD : 0<s+m-1 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hd (show 0≤m by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 hq.le
  have h3 : (m-1)*m*m-(s+m-1)<f*(s+m-1)*(m-1) := by
    calc
      _ < (s+m-1)*(m*m-r) := by nlinarith only [F.hi]
      _ = _ := by rw [← F.avg]; ring
  have h4 : (c*m)*(s+m-1)*(m-1)<f*(s+m-1)*(m-1) := by
    nlinarith only [h2,h3,hmargin]
  exact (mul_lt_mul_right hD).mp ((mul_lt_mul_right hq).mp h4)

theorem unused_bounds (F : Frame s m r f k) (hs : 11≤s) (hm : 2*s≤m) :
    2*(s-1)/3-3<m-k ∧ (m-k)*(s+m-1)*(m-1)<s*m*m := by
  have hq : 0<m-1 := by linarith
  have hD : 0<s+m-1 := by linarith
  have hu := average_upper F (by linarith)
  have h₀ : (2/3:ℚ)*(s+m-1)≤m := by linarith
  have h₁ := mul_le_mul_of_nonneg_right h₀ (show 0≤s-1 by linarith)
  have h₂ : (f+2*(s-1)/3)*(s+m-1)≤m*(s+m-1) := by
    nlinarith only [hu,h₁]
  have h₃ := (mul_le_mul_right hD).mp h₂
  have h₄ : m-k<m-f+1 := by linarith [F.lower]
  have h₅ := mul_lt_mul_of_pos_right h₄ hq
  have h₆ : (m-f+1)*(m-1)=r-1 := by nlinarith only [F.avg]
  rw [h₆] at h₅
  have h₇ := mul_lt_mul_of_pos_right h₅ hD
  exact ⟨by linarith [F.upper],by nlinarith only [h₇,F.hi]⟩

theorem rank_lower (F : Frame s m r f k) (c : ℚ) (hm : 2≤m) (hs : 0≤s)
    (hd : c*(s+m-1)≤m) : c*s*m≤r := by
  have hD : 0<s+m-1 := by linarith
  have H := mul_le_mul_of_nonneg_right hd (mul_nonneg hs (by linarith : 0≤m))
  apply (mul_le_mul_right hD).mp
  nlinarith only [H,F.lo]

theorem far_upper (hs : 11≤s) (hm : 2*s≤m)
    (hprod : (m-k)*(s+m-1)*(m-1)<s*m*m) : m-k≤s := by
  have hq : 0<m-1 := by linarith
  have hD : 0<s+m-1 := by linarith
  have H := mul_nonneg (show 0≤s-3 by linarith) (show 0≤m-1 by linarith)
  have h₁ : m*m≤(s+m-1)*(m-1) := by nlinarith only [H,hs,hm]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤s by linarith)
  have h₃ : (m-k)*(s+m-1)*(m-1)<s*(s+m-1)*(m-1) :=
    hprod.trans_le (by simpa only [mul_assoc] using h₂)
  exact le_of_lt ((mul_lt_mul_right hD).mp ((mul_lt_mul_right hq).mp h₃))

theorem near_upper (hs : 20≤s) (hm : 2*s≤m) (hM : m<4*s)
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

end Rational

structure LocalFacts (s m k B G H : ℕ) : Prop where
  fit : B≤k
  own : k≤m
  out : B≤m
  carrier : (m-k+G)^2-G≤expected (2*s) m-B-k
  rank : H≤m
  closed : closedCost k (m-k) G H (expected (2*s) m-B-k)

theorem facts_of_bounds (s m k B G H C : ℕ)
    (hG : 1≤G) (hk : k≤m) (hB : B≤k)
    (hH : H≤m) (hkH : H≤k) (huH : H≤2*(m-k))
    (hgap : 2*G-1≤k-H)
    (hC : ((3*(H:ℤ)^2+3)/4)=(C:ℤ))
    (hcarrier : (((m-k:ℕ):ℚ)+G)^2≤((expected (2*s) m-B-k:ℕ):ℚ)+G)
    (hcost : (H:ℚ)*((m:ℚ)+((m-k:ℕ):ℚ))≤
      ((expected (2*s) m-B-k:ℕ):ℚ)+C) :
    LocalFacts s m k B G H := by
  have hc : (m-k+G)^2≤expected (2*s) m-B-k+G := by exact_mod_cast hcarrier
  have hcost' : H*(m+(m-k))≤expected (2*s) m-B-k+C := by exact_mod_cast hcost
  have he : k+2*(m-k)=m+(m-k) := by omega
  have he' : (k:ℤ)+2*((m-k:ℕ):ℤ)=(m:ℤ)+((m-k:ℕ):ℤ) := by exact_mod_cast he
  refine ⟨hB,hk,hB.trans hk,by omega,hH,hG,hkH,huH,hgap,?_⟩
  rw [hC,he']
  have HH : (H:ℤ)*((m:ℤ)+((m-k:ℕ):ℤ))≤
      ((expected (2*s) m-B-k:ℕ):ℤ)+(C:ℤ) := by exact_mod_cast hcost'
  omega

/-- Case A, for any block and either its incoming or outgoing
weight. The original closed H=6 estimate is unchanged. -/
theorem far_facts (s m i B : ℕ) (hs : 11≤s) (hm : 4*s≤m)
    (hi : i<s) (hb : (B:ℚ)≤2*(m:ℚ)/3+3) :
    LocalFacts s m (marksAt s (m-1) (expected (2*s) m)
      (m*m-expected (2*s) m) i) B 4 6 := by
  let r := expected (2*s) m
  let v := m*m-r
  let q := m-1
  let k := marksAt s q r v i
  let f : ℚ := (v:ℚ)/q
  have F : Frame (s:ℚ) (m:ℚ) (r:ℚ) f (k:ℚ) := frame s m i hs (by omega) hi
  have hs' : (11:ℚ)≤s := by exact_mod_cast hs
  have hm' : 4*(s:ℚ)≤m := by exact_mod_cast hm
  have hM : (44:ℚ)≤m := by linarith
  have hmargin := mul_nonneg (show 0≤(m:ℚ)-44 by linarith)
    (show 0≤(m:ℚ) by linarith)
  have hfl := average_lower F (4/5) (by linarith) (by linarith)
    (by linarith) (by nlinarith only [hmargin,hm',hM])
  obtain ⟨hul,hup⟩ := unused_bounds F hs' (by linarith)
  have hkm' : (k:ℚ)≤m := by linarith
  have hkm : k≤m := by exact_mod_cast hkm'
  let u := m-k
  have hu : (u:ℚ)=(m:ℚ)-k := by dsimp [u]; rw [Nat.cast_sub hkm]
  have hu₀ : (0:ℚ)≤u := by positivity
  have hu₁ : (u:ℚ)≤s := by
    rw [hu]
    exact far_upper hs' (by linarith) hup
  have hkB' : (B:ℚ)≤k := by linarith [F.lower]
  have hkB : B≤k := by exact_mod_cast hkB'
  have hrlo := rank_lower F (4/5) (by linarith) (by linarith) (by linarith)
  let E := r-B-k
  have hE₀ : r≤E+B+k := by dsimp [E]; omega
  have hE₁ : (r:ℚ)≤(E:ℚ)+B+k := by exact_mod_cast hE₀
  have hE : (2*(2*(s:ℚ))/5-5/3)*(m:ℚ)-3≤E := by
    nlinarith only [hrlo,hE₁,hb,hkm']
  obtain ⟨hc,hcost⟩ := SquareGroupedArithmetic.even_far_pair (2*(s:ℚ))
    (m:ℚ) (u:ℚ) (E:ℚ) (by linarith) hm' hu₀ (by linarith) hE
  have hk13' : (13:ℚ)≤k := by linarith [F.lower]
  have hk13 : 13≤k := by exact_mod_cast hk13'
  have hu3' : (3:ℚ)≤u := by rw [hu]; linarith
  have hu3 : 3≤u := by exact_mod_cast hu3'
  apply facts_of_bounds s m k B 4 6 27 (by decide) hkm hkB
    (by omega) (by omega) (by change 6≤2*u; omega) (by omega) (by decide)
  · change ((u:ℚ)+4)^2≤(E:ℚ)+4
    linarith
  · change (6:ℚ)*((m:ℚ)+u)≤(E:ℚ)+27
    linarith

/-- Case B, for any block and either of its packing weights. -/
theorem near_facts (s m i B : ℕ) (hs : 20≤s) (hm : 2*s≤m)
    (hM : m<4*s) (hi : i<s) (hb : (B:ℚ)≤(m:ℚ)/2+4) :
    LocalFacts s m (marksAt s (m-1) (expected (2*s) m)
      (m*m-expected (2*s) m) i) B 5 8 := by
  let r := expected (2*s) m
  let v := m*m-r
  let q := m-1
  let k := marksAt s q r v i
  let f : ℚ := (v:ℚ)/q
  have F : Frame (s:ℚ) (m:ℚ) (r:ℚ) f (k:ℚ) := frame s m i (by omega) hm hi
  have hs' : (20:ℚ)≤s := by exact_mod_cast hs
  have hm' : 2*(s:ℚ)≤m := by exact_mod_cast hm
  have hM' : (m:ℚ)<4*s := by exact_mod_cast hM
  have h40 : (40:ℚ)≤m := by linarith
  have hmargin := mul_nonneg (show 0≤(m:ℚ)-40 by linarith)
    (show 0≤(m:ℚ) by linarith)
  have hfl := average_lower F (2/3) (by linarith) (by linarith)
    (by linarith) (by nlinarith only [hmargin,hm',h40])
  obtain ⟨hul,hup⟩ := unused_bounds F (by linarith) hm'
  have hkm' : (k:ℚ)≤m := by linarith
  have hkm : k≤m := by exact_mod_cast hkm'
  let u := m-k
  have hu : (u:ℚ)=(m:ℚ)-k := by dsimp [u]; rw [Nat.cast_sub hkm]
  have hu₀ : (0:ℚ)≤u := by positivity
  have hu₁ : (u:ℚ)≤4*(s:ℚ)/5+3/5 := by
    rw [hu]
    exact near_upper hs' hm' hM' hup
  have hkB' : (B:ℚ)≤k := by linarith [F.lower]
  have hkB : B≤k := by exact_mod_cast hkB'
  have hrlo := rank_lower F (2/3) (by linarith) (by linarith) (by linarith)
  let E := r-B-k
  have hE₀ : r≤E+B+k := by dsimp [E]; omega
  have hE₁ : (r:ℚ)≤(E:ℚ)+B+k := by exact_mod_cast hE₀
  have hE : (2*(s:ℚ)/3-3/2)*(m:ℚ)-4≤E := by
    nlinarith only [hrlo,hE₁,hb,hkm']
  obtain ⟨hc,hcost⟩ := SquareGroupedArithmetic.even_near_pair (2*(s:ℚ))
    (m:ℚ) (u:ℚ) (E:ℚ) (by linarith) hm' hu₀ (by linarith) hE
  have hk17' : (17:ℚ)≤k := by linarith [F.lower]
  have hk17 : 17≤k := by exact_mod_cast hk17'
  have hu4' : (4:ℚ)≤u := by rw [hu]; linarith
  have hu4 : 4≤u := by exact_mod_cast hu4'
  apply facts_of_bounds s m k B 5 8 48 (by decide) hkm hkB
    (by omega) (by omega) (by change 8≤2*u; omega) (by omega) (by decide)
  · change ((u:ℚ)+5)^2≤(E:ℚ)+5
    linarith
  · change (8:ℚ)*((m:ℚ)+u)≤(E:ℚ)+48
    linarith

theorem bounded_of_fixed (s m G H : ℕ) (ha : 8≤2*s) (hm : 2*s≤m)
    (hG : 1≤G) (hH : 0<H) (hneed : 2*G-1≤H+1)
    (P : ℕ → Pack) (hP : ∀ c,Packed (P c) c G)
    (h0 : P 0=fun _ => 0)
    (hfacts : ∀ i : Fin s,∀ j : ℕ,
      LocalFacts s m
        (marksAt s (m-1) (expected (2*s) m) (m*m-expected (2*s) m) i.val)
        (weight (P (halfCarry s (m-1) (m*m-expected (2*s) m) j)))
        G H) :
    BoundedSquare (2*s) m := by
  let q := m-1
  let r := expected (2*s) m
  let v := m*m-r
  let C := countsOf s q r v P
  have hq : 0<q := by dsimp [q]; omega
  have ht : s*v≤q*r := (rank_data s m (by omega) hm).2.2.2.1
  have hmarks (i : Fin s) : marks C i=marksAt s q r v i.val :=
    marks_eq s q r v P i (hfacts i i.val).fit
  apply bounded_of_numeric C m (fun _ => G) (fun _ => G) (fun _ => H) ha hm
  · simp_rw [hmarks]
    exact sum_marks s q r v (by omega) hq ht
  · intro i
    have hF := hfacts i (i.val+1)
    obtain ⟨hB,hS⟩ := outgoing_eq s q r v P G hP h0 i
    obtain ⟨hGin,hGout⟩ := boundsOf s q r v P G hG hP i
    have hcarry := carry_budget s q r v i.val hq i.isLt ht
    change numeric (countsOf s q r v P) m i G G H
    unfold numeric
    simp only [marks_eq s q r v P i (hfacts i i.val).fit,hB,
      incoming_eq s q r v P G hP,hS]
    have hL : 2*m-2=2*q := by dsimp [q]; omega
    rw [hL]
    exact ⟨hF.own,hF.out,hGin,hGout,hF.carrier,hcarry,hH,hF.rank,hneed,
      Or.inr (Or.inl hF.closed)⟩

theorem far (a m : ℕ) (ha : 22≤a) (he : a%2=0) (hm : 2*a≤m) :
    BoundedSquare a m := by
  obtain ⟨s,rfl⟩ : ∃ s : ℕ,a=2*s := ⟨a/2,by omega⟩
  apply bounded_of_fixed s m 4 6 (by omega) (by omega) (by decide) (by decide)
    (by decide) pack4 (fun c => (pack4_ok c).1) pack4_zero
  intro i j
  apply far_facts s m i.val _ (by omega) (by omega) i.isLt
  have hc := carry_lt s (m-1) (m*m-expected (2*s) m) j (by omega)
  have h := (pack4_ok (halfCarry s (m-1) (m*m-expected (2*s) m) j)).2
  have hb : 3*weight (pack4 (halfCarry s (m-1) (m*m-expected (2*s) m) j))≤2*m+9 := by omega
  have H : 3*(weight (pack4 (halfCarry s (m-1) (m*m-expected (2*s) m) j)):ℚ)≤2*(m:ℚ)+9 := by
    exact_mod_cast hb
  linarith

theorem near (a m : ℕ) (ha : 40≤a) (he : a%2=0) (hm : a≤m)
    (hM : m<2*a) : BoundedSquare a m := by
  obtain ⟨s,rfl⟩ : ∃ s : ℕ,a=2*s := ⟨a/2,by omega⟩
  apply bounded_of_fixed s m 5 8 (by omega) hm (by decide) (by decide)
    (by decide) pack5 (fun c => (pack5_ok c).1) pack5_zero
  intro i j
  apply near_facts s m i.val _ (by omega) hm (by omega) i.isLt
  have hc := carry_lt s (m-1) (m*m-expected (2*s) m) j (by omega)
  have h := (pack5_ok (halfCarry s (m-1) (m*m-expected (2*s) m) j)).2
  have hb : 4*weight (pack5 (halfCarry s (m-1) (m*m-expected (2*s) m) j))≤2*m+16 := by omega
  have H : 4*(weight (pack5 (halfCarry s (m-1) (m*m-expected (2*s) m) j)):ℚ)≤2*(m:ℚ)+16 := by
    exact_mod_cast hb
  linarith

/-- All admissible even first axes, with the original rank, grid,
and quantifier order. -/
theorem all_even (a m : ℕ) (ha : 4≤a) (he : a%2=0) (h6 : a≠6) (hm : a≤m) :
    BoundedSquare a m :=
  EvenAnchorIntegration.all_even_of_analytic far near a m ha he h6 hm

#print axioms far_facts
#print axioms near_facts
#print axioms bounded_of_fixed
#print axioms all_even

end ResearchVerification.Friedland.SquareH2.EvenAnalyticClosure
