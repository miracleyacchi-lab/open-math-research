import Triples
-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompactScheduleBridge
section




/-! Transport the already checked 495 compact arithmetic certificates
to the original schedule interfaces. No original finite schedule
library is imported. The odd endpoint still takes NormalizedOvermark
as an explicit premise. The even endpoint uses the retained actual
pair geometry. Staged source, awaiting strict verification. -/
namespace ResearchVerification.Friedland.SquareH2.CompactScheduleBridge

open scoped Nat BigOperators
open SquareWidthAnchors (BoundedSquare expected)
open CompactCarry (Code codes rows)

abbrev saved (i : Fin 495) : Code :=
  codes[i.val]?.getD ⟨0,0,0,0,0,0⟩

/-- The exact old final pair gate, on an arbitrary first-axis count.
Every other conjunct is identical to the already checked audit. -/
def OriginalPair {s : ℕ} (C : EvenCountSchedule.Counts s) (a m : ℕ)
    (i : Fin s) (Gin Gout H : ℕ) : Prop :=
  let k := EvenCountSchedule.marks C i
  let B := EvenCountSchedule.nextSize C i
  let r := expected a m
  let u := m-k
  let E := r-B-k
  k ≤ m ∧ B ≤ m ∧
    EvenCountSchedule.inBound C i Gin ∧ EvenCountSchedule.outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+EvenCountSchedule.incoming C i ≤ k*(2*m-2)+EvenCountSchedule.nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ EvenCountSchedule.closedCost k u Gin H E ∨
      EvenCountSchedule.exactCost k u Gin H E)

theorem pair_sound {s : ℕ} (C : EvenCountSchedule.Counts s) (a m : ℕ)
    (i : Fin s) (Gin Gout H : ℕ)
    (h : CompactCarryFast.pairGate C a m i Gin Gout H) :
    OriginalPair C a m i Gin Gout H := by
  let k := EvenCountSchedule.marks C i
  let B := EvenCountSchedule.nextSize C i
  let r := expected a m
  let u := m-k
  let E := r-B-k
  change k ≤ m ∧ B ≤ m ∧
    EvenCountSchedule.inBound C i Gin ∧ EvenCountSchedule.outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+EvenCountSchedule.incoming C i ≤ k*(2*m-2)+EvenCountSchedule.nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ (1≤Gin ∧ CompactCarryFast.endpointTest k u Gin H E)) at h
  obtain ⟨hk,hB,hin,hout,hscalar,hcarry,hpos,hHm,hneed,hgate⟩ := h
  refine ⟨hk,hB,hin,hout,hscalar,hcarry,hpos,hHm,hneed,?_⟩
  rcases hgate with hamb|⟨hG,hend⟩
  · exact Or.inl hamb
  · right
    right
    have hku : k+u=m := by dsimp [u]; omega
    exact ExactCostBridge.exactCost_of_endpointTest k u Gin H E hG (by omega) hend

/-- For every even code the actual old numeric test follows. -/
theorem even_of_check (w : Code) (he : w.a%2=0)
    (h : CompactCarryFast.Check w) : BoundedSquare w.a w.m := by
  let s := w.a/2
  let rs := rows w
  let C := EvenCountSchedule.counts s rs
  have ha : 2*s=w.a := by dsimp [s]; omega
  have hw : 8≤w.a := h.1
  have hm : w.a≤w.m := h.2.1
  have hr : (∑ i : Fin s,EvenCountSchedule.marks C i)=expected (2*s) w.m := by
    rw [ha]
    exact h.2.2.1
  have hn (i : Fin s) : EvenCountSchedule.numeric C w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i) := by
    have hi : ¬(w.a%2=1 ∧ i.val=0) := by omega
    have H := h.2.2.2 i
    dsimp only at H
    rw [if_neg hi] at H
    have J := pair_sound C w.a w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i) H
    change OriginalPair C (2*s) w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i)
    rw [ha]
    exact J
  rw [←ha]
  exact EvenCountSchedule.bounded_of_rows s w.m rs (by omega) (by omega) hr hn

/-- No triple geometry is needed to turn a checked odd code into the
original Valid proposition. In particular no new conditions on
actual point labels or group sizes are assumed. -/
theorem odd_valid_of_check (w : Code) (ho : w.a%2=1)
    (h : CompactCarryFast.Check w) (hs : 0<w.a/2) :
    OddCountSchedule.Valid (w.a/2) w.m hs (rows w) := by
  let s := w.a/2
  let rs := rows w
  let C := EvenCountSchedule.counts s rs
  have ha : 2*s+1=w.a := by dsimp [s]; omega
  refine ⟨?_,?_,?_⟩
  · change (∑ i : Fin s,EvenCountSchedule.marks C i)=expected (2*s+1) w.m
    rw [ha]
    exact h.2.2.1
  · let i : Fin s := ⟨0,hs⟩
    have H := h.2.2.2 i
    have hi : w.a%2=1 ∧ i.val=0 := ⟨ho,rfl⟩
    dsimp only at H
    rw [if_pos hi] at H
    change CompactCarryFast.headGate C (2*s+1) w.m i
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i)
    rw [ha]
    exact H
  · intro i hi
    have H := h.2.2.2 i
    have hnot : ¬(w.a%2=1 ∧ i.val=0) := by omega
    dsimp only at H
    rw [if_neg hnot] at H
    have J := pair_sound C w.a w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i) H
    change OriginalPair C (2*s+1) w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i)
    rw [ha]
    exact J

theorem odd_of_check (hT : OddHeadScheduleIntegration.NormalizedOvermark)
    (w : Code) (ho : w.a%2=1) (h : CompactCarryFast.Check w) :
    BoundedSquare w.a w.m := by
  let s := w.a/2
  have hw : 8≤w.a := h.1
  have hm : w.a≤w.m := h.2.1
  have hs : 0<s := by dsimp [s]; omega
  have ha : 2*s+1=w.a := by dsimp [s]; omega
  have hv := odd_valid_of_check w ho h hs
  rw [←ha]
  exact OddHeadScheduleIntegration.bounded_of_valid hT s w.m hs
    (by omega) (by omega) (rows w) hv

/-- All archived even cases, with actual three-arm bounded witnesses. -/
theorem even_saved (i : Fin 495) (he : (saved i).a%2=0) :
    BoundedSquare (saved i).a (saved i).m :=
  even_of_check (saved i) he (CompactCarryFast.all_codes i)

/-- The already verified 495-case arithmetic database has now a
single geometric interface, conditional only on the original triple
overmark input in the odd branch. Not the whole official H2. -/
theorem saved_of_overmark (hT : OddHeadScheduleIntegration.NormalizedOvermark)
    (i : Fin 495) : BoundedSquare (saved i).a (saved i).m := by
  have H : CompactCarryFast.Check (saved i) := CompactCarryFast.all_codes i
  by_cases he : (saved i).a%2=0
  · exact even_of_check _ he H
  · exact odd_of_check hT _ (by omega) H


end ResearchVerification.Friedland.SquareH2.CompactScheduleBridge

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionMiddleCodes
section




/-! The forty even middle anchors omitted from the earlier 880-case
inventory. Use one formula, cap four, no individual group rows. -/
namespace ResearchVerification.Friedland.SquareH2.MiddleCodes

open CompactCarry CompactCarryFast SquareWidthAnchors

def code (a m : ℕ) : Code :=
  ⟨a,m,0,0,(5^(a/2+1)-1)/2,0⟩

def middleCode (i : Fin 40) : Code :=
  let p := CompleteCoverage.middle[i.val]?.getD (0,0)
  code p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch0 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨0+j.val,by omega⟩)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch1 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨10+j.val,by omega⟩)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch2 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨20+j.val,by omega⟩)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch3 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨30+j.val,by omega⟩)=true := by
  decide +kernel

theorem all_checks (i : Fin 40) : fastCheck (middleCode i)=true := by
  let n := i.val
  have hn : n < 40 := i.isLt
  change fastCheck (middleCode ⟨n,hn⟩)=true
  by_cases h0 : n < 10
  · have H := batch0 ⟨n-0,by omega⟩
    have he : (⟨0+(n-0),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
      apply Fin.ext
      change 0+(n-0)=n
      omega
    simpa only [he] using H
  by_cases h1 : n < 20
  · have H := batch1 ⟨n-10,by omega⟩
    have he : (⟨10+(n-10),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
      apply Fin.ext
      change 10+(n-10)=n
      omega
    simpa only [he] using H
  by_cases h2 : n < 30
  · have H := batch2 ⟨n-20,by omega⟩
    have he : (⟨20+(n-20),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
      apply Fin.ext
      change 20+(n-20)=n
      omega
    simpa only [he] using H
  have H := batch3 ⟨n-30,by omega⟩
  have he : (⟨30+(n-30),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
    apply Fin.ext
    change 30+(n-30)=n
    omega
  simpa only [he] using H

set_option maxRecDepth 100000 in
theorem all_even (i : Fin 40) : (middleCode i).a%2=0 := by
  have H : ∀ j : Fin 40,(middleCode j).a%2=0 := by decide +kernel
  exact H i

theorem bounded (i : Fin 40) :
    BoundedSquare (middleCode i).a (middleCode i).m :=
  CompactScheduleBridge.even_of_check _ (all_even i) (fast_sound _ (all_checks i))

end ResearchVerification.Friedland.SquareH2.MiddleCodes

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionUniformBands
section





/-! Exact rational inequalities for thirteen unbounded bands.
These inequalities do not themselves assert geometric rank.
The fixed allocation and its connection to the retained pair/head
gates are described in PROOF.md. Staged source candidate. -/
namespace ResearchVerification.Friedland.SquareH2.RefinedUniformBands

def QuadOK (A q l z : ℚ) : Prop :=
  0 ≤ q ∧ 0 ≤ 2*q*A+l ∧ 0 ≤ q*A^2+l*A+z

instance (A q l z : ℚ) : Decidable (QuadOK A q l z) := by
  unfold QuadOK
  infer_instance

theorem quad_nonneg (A q l z a : ℚ) (h : QuadOK A q l z)
    (ha : A ≤ a) : 0 ≤ q*a^2+l*a+z := by
  obtain ⟨hq,hl,hz⟩ := h
  have h1 := mul_nonneg hq (sq_nonneg (a-A))
  have h2 := mul_nonneg hl (sub_nonneg.mpr ha)
  calc
    0 ≤ q*(a-A)^2+(2*q*A+l)*(a-A)+(q*A^2+l*A+z) :=
      add_nonneg (add_nonneg h1 h2) hz
    _ = _ := by ring

def AffineOK (A c lam mu nu xi z : ℚ) : Prop :=
  0 ≤ lam ∧ 0 ≤ lam*A+mu ∧ QuadOK A (lam*c+nu) (mu*c+xi) z

instance (A c lam mu nu xi z : ℚ) :
    Decidable (AffineOK A c lam mu nu xi z) := by
  unfold AffineOK
  infer_instance

theorem affine_nonneg (A c lam mu nu xi z a m : ℚ)
    (h : AffineOK A c lam mu nu xi z)
    (ha : A ≤ a) (hm : c*a ≤ m) :
    0 ≤ (lam*a+mu)*m+nu*a^2+xi*a+z := by
  obtain ⟨hl,hA,hq⟩ := h
  have hcoef : 0 ≤ lam*a+mu := by
    have hp := mul_nonneg hl (sub_nonneg.mpr ha)
    nlinarith only [hp,hA]
  have hp := mul_nonneg hcoef (sub_nonneg.mpr hm)
  have hq' := quad_nonneg A (lam*c+nu) (mu*c+xi) z a hq ha
  nlinarith only [hp,hq']

structure Band where
  A : ℚ
  c : ℚ
  alpha : ℚ
  beta : ℚ
  eta : ℚ
  G : ℚ
  b : ℚ
  C : ℚ
  H : ℚ
  J : ℚ

def Band.Valid (w : Band) : Prop :=
  0 ≤ w.c ∧ 0 ≤ w.alpha ∧ 1 ≤ w.G ∧ 1 ≤ w.H ∧
  0 ≤ 2*w.alpha-w.b ∧
  0 ≤ (2*w.alpha-w.b)*w.c*w.A-1-w.C ∧
  w.H+2*w.G-1 ≤ 2*w.alpha*w.c*w.A-1 ∧
  w.H/2-1 ≤ w.alpha*(w.A-2)-3 ∧
  w.J+3 ≤ w.c*w.A ∧
  AffineOK w.A w.c w.alpha (-(w.b+1)) (-w.beta^2)
    (2*w.alpha^2-2*w.beta*w.eta-(2*w.G-1)*w.beta)
    (-w.C-w.eta^2-(2*w.G-1)*w.eta-w.G^2+w.G) ∧
  AffineOK w.A w.c w.alpha (-(w.b+w.H+1)) 0
    (2*w.alpha^2-(w.H-1)*w.beta)
    (-w.C-(w.H-1)*w.eta+3*w.H^2/4) ∧
  AffineOK w.A w.c (3*w.alpha) (-(3*w.b+3+2*w.J+2)) 0
    (6*w.alpha^2) (w.J^2+2*w.J+2-3*w.C) ∧
  AffineOK w.A w.c w.alpha (-(w.b+4)) 0 (2*w.alpha^2) (4-w.C)

instance (w : Band) : Decidable w.Valid := by
  unfold Band.Valid
  infer_instance

/-- Every rational estimate is uniform in a and m.
The lower bound for u is strict; integer rounding is done
in the actual allocation, not in this rational lemma. -/
theorem gate_bounds (w : Band) (hw : w.Valid)
    (a m r k u B : ℚ)
    (ha : w.A ≤ a) (hm : w.c*a ≤ m)
    (hr : w.alpha*a*m+2*w.alpha^2*a ≤ r)
    (hk : 2*w.alpha*m-1 < k)
    (hu : w.alpha*(a-2)-3 < u)
    (hu0 : 0 ≤ u) (hub : u ≤ w.beta*a+w.eta)
    (hB : B ≤ w.b*m+w.C) (hku : k+u=m) :
    B ≤ k ∧ w.H+2*w.G-1 ≤ k ∧ w.H/2-1 < u ∧ w.J+3 ≤ m ∧
    (u+w.G)^2-w.G ≤ r-B-k ∧
    w.H*(m+u)-3*w.H^2/4 ≤ r-B-k ∧
    4*m-4 ≤ r-B ∧
    (2*w.J+2)*m-w.J^2-2*w.J-2 ≤ 3*(r-B-m) := by
  obtain ⟨hc,halpha,hG,hH,hfitcoef,hfit,hkmin,humin,hmmin,hs,hp,ht,h0⟩ := hw
  have hm0 : w.c*w.A ≤ m := (mul_le_mul_of_nonneg_left ha hc).trans hm
  have hfitprod := mul_nonneg hfitcoef (sub_nonneg.mpr hm0)
  have hkprod := mul_nonneg (show 0 ≤ 2*w.alpha by linarith only [halpha])
    (sub_nonneg.mpr hm0)
  have huprod := mul_nonneg halpha (sub_nonneg.mpr ha)
  have hs' := affine_nonneg _ _ _ _ _ _ _ a m hs ha hm
  have hp' := affine_nonneg _ _ _ _ _ _ _ a m hp ha hm
  have ht' := affine_nonneg _ _ _ _ _ _ _ a m ht ha hm
  have h0' := affine_nonneg _ _ _ _ _ _ _ a m h0 ha hm
  have hsq := mul_nonneg (sub_nonneg.mpr hub)
    (show 0 ≤ w.beta*a+w.eta+u+2*w.G-1 by linarith only [hub,hu0,hG])
  have hlin := mul_nonneg (sub_nonneg.mpr hub)
    (show 0 ≤ w.H-1 by linarith only [hH])
  refine ⟨?_,?_,?_,hmmin.trans hm0,?_,?_,?_,?_⟩
  · nlinarith only [hfitprod,hfit,hk,hB]
  · nlinarith only [hkprod,hkmin,hk]
  · nlinarith only [huprod,humin,hu]
  · nlinarith only [hs',hsq,hr,hB,hku]
  · nlinarith only [hp',hlin,hr,hB,hku]
  · nlinarith only [h0',hr,hB]
  · nlinarith only [ht',hr,hB]

def band0 : Band := ⟨23,17/10,17/44,2/5,1,4,2/3,3,6,8⟩
theorem valid0 : band0.Valid := by decide +kernel

def band1 : Band := ⟨29,13/10,13/36,17/44,1,5,1/2,4,8,10⟩
theorem valid1 : band1.Valid := by decide +kernel

def band2 : Band := ⟨19,27/10,27/64,1/2,0,4,2/3,3,6,8⟩
theorem valid2 : band2.Valid := by decide +kernel

def band3 : Band := ⟨21,7/4,7/18,2/5,1,4,2/3,3,6,8⟩
theorem valid3 : band3.Valid := by decide +kernel

def band4 : Band := ⟨17,11/2,11/24,1/2,0,4,2/3,3,6,8⟩
theorem valid4 : band4.Valid := by decide +kernel

def band5 : Band := ⟨30,23/20,23/66,13/36,1,5,1/2,4,8,10⟩
theorem valid5 : band5.Valid := by decide +kernel

def band6 : Band := ⟨28,7/5,7/19,17/44,1,5,1/2,4,8,10⟩
theorem valid6 : band6.Valid := by decide +kernel

def band7 : Band := ⟨27,31/20,31/82,17/44,1,5,1/2,4,8,10⟩
theorem valid7 : band7.Valid := by decide +kernel

def band8 : Band := ⟨20,11/5,11/27,1/2,0,4,2/3,3,6,8⟩
theorem valid8 : band8.Valid := by decide +kernel

def band9 : Band := ⟨18,71/20,71/162,1/2,0,4,2/3,3,6,8⟩
theorem valid9 : band9.Valid := by decide +kernel

def band10 : Band := ⟨31,21/20,21/62,23/66,1,5,1/2,4,8,10⟩
theorem valid10 : band10.Valid := by decide +kernel

def band11 : Band := ⟨25,33/20,33/86,17/44,1,4,2/3,3,6,8⟩
theorem valid11 : band11.Valid := by decide +kernel

def band12 : Band := ⟨29,5/4,5/14,13/36,1,5,1/2,4,8,10⟩
theorem valid12 : band12.Valid := by decide +kernel

end ResearchVerification.Friedland.SquareH2.RefinedUniformBands

end

-- ResearchVerification.Friedland.SquareH2.EvenFixedAllocation
section



/-! The fixed-floor allocation in cases A and B of even-grouped-closure.
Use q=m-1 and half-carries. The terminal excess is the actual ceiling
slack, not an additional point. This file contains only arithmetic and
the actual finite group-count realization. -/

namespace ResearchVerification.Friedland.SquareH2.EvenFixedAllocation

open SquareWidthAnchors EvenCountSchedule
open scoped Nat BigOperators

def cumulativeCount (s q r v i : ℕ) : ℕ := if i < s then i*v/q else r
def halfCarry (s q v i : ℕ) : ℕ := if i < s then i*v%q else 0
def marksAt (s q r v i : ℕ) : ℕ :=
  cumulativeCount s q r v (i+1)-cumulativeCount s q r v i

theorem carry_lt (s q v i : ℕ) (hq : 0 < q) :
    halfCarry s q v i < q := by
  unfold halfCarry
  split
  · exact Nat.mod_lt _ hq
  · exact hq

theorem prefix_step (s q r v i : ℕ) (hq : 0 < q) (ht : s*v ≤ q*r) :
    cumulativeCount s q r v i ≤ cumulativeCount s q r v (i+1) := by
  by_cases hi : i+1 < s
  · have hj : i < s := by omega
    simp only [cumulativeCount,if_pos hi,if_pos hj]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right v (Nat.le_succ i))
  · by_cases hj : i < s
    · simp only [cumulativeCount,if_neg hi,if_pos hj]
      have h₁ := Nat.mod_add_div (i*v) q
      have h₂ := Nat.mul_le_mul_right v (show i ≤ s by omega)
      by_contra! H
      have hh := mul_lt_mul_of_pos_left H hq
      omega
    · simp [cumulativeCount,hi,hj]

theorem prefix_relation (s q r v j : ℕ) (hj : j ≤ s)
    (ht : s*v ≤ q*r) :
    q*cumulativeCount s q r v j+halfCarry s q v j=
      j*v+(if j=s then q*r-s*v else 0) := by
  by_cases h : j < s
  · have hne : j≠s := by omega
    simp only [cumulativeCount,halfCarry,if_pos h,if_neg hne,add_zero]
    simpa only [add_comm] using Nat.mod_add_div (j*v) q
  · have he : j=s := by omega
    subst j
    simp only [cumulativeCount,halfCarry,lt_irrefl,if_false,if_true,add_zero]
    omega

theorem transition (s q r v i : ℕ) (hq : 0 < q) (hi : i < s)
    (ht : s*v ≤ q*r) :
    q*marksAt s q r v i+halfCarry s q v (i+1)=
      v+halfCarry s q v i+(if i+1=s then q*r-s*v else 0) := by
  have h₀ := prefix_relation s q r v i (by omega) ht
  have h₁ := prefix_relation s q r v (i+1) (by omega) ht
  have hne : i≠s := by omega
  rw [if_neg hne,add_zero] at h₀
  have hN := prefix_step s q r v i hq ht
  have hK : cumulativeCount s q r v i+marksAt s q r v i=cumulativeCount s q r v (i+1) := by
    unfold marksAt
    omega
  have hmul := congrArg (fun n : ℕ => q*n) hK
  rw [Nat.mul_add] at hmul
  have hI : (i+1)*v=i*v+v := by ring
  omega

theorem carry_budget (s q r v i : ℕ) (hq : 0 < q) (hi : i < s)
    (ht : s*v ≤ q*r) :
    2*v+2*halfCarry s q v i ≤
      marksAt s q r v i*(2*q)+2*halfCarry s q v (i+1) := by
  have h := transition s q r v i hq hi ht
  have he : marksAt s q r v i*(2*q)=2*(q*marksAt s q r v i) := by ring
  rw [he]
  omega

private theorem sum_diffs (s : ℕ) (N : ℕ → ℕ)
    (h : ∀ i,N i ≤ N (i+1)) :
    (∑ i : Fin s, (N (i.val+1)-N i.val))=N s-N 0 := by
  induction s generalizing N with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    have H := ih (fun j => N (j+1)) (fun j => h (j+1))
    change N 1-N 0+(∑ i : Fin s, (N (i.val+1+1)-N (i.val+1)))=N (s+1)-N 0
    rw [H]
    have hm : Monotone N := monotone_nat_of_le_succ h
    have hh : N 1 ≤ N (s+1) := hm (by omega)
    have h0 : N 0 ≤ N 1 := h 0
    change N 1-N 0+(N (s+1)-N 1)=N (s+1)-N 0
    omega

theorem sum_marks (s q r v : ℕ) (hs : 0 < s) (hq : 0 < q)
    (ht : s*v ≤ q*r) :
    (∑ i : Fin s,marksAt s q r v i.val)=r := by
  unfold marksAt
  rw [sum_diffs s (cumulativeCount s q r v) (fun i => prefix_step s q r v i hq ht)]
  simp [cumulativeCount,hs]

/-- Exact rounding in half-carry coordinates. -/
theorem rank_data (s m : ℕ) (hs : 2 ≤ s) (hm : 2*s ≤ m) :
    let q := m-1
    let r := expected (2*s) m
    let v := m*m-r
    r ≤ m*m ∧ s*m*m ≤ (s+q)*r ∧ (s+q)*r < s*m*m+(s+q) ∧
      s*v ≤ q*r ∧ q*r-s*v < s+q := by
  let q := m-1
  let r := expected (2*s) m
  let v := m*m-r
  change r ≤ m*m ∧ s*m*m ≤ (s+q)*r ∧ (s+q)*r < s*m*m+(s+q) ∧
    s*v ≤ q*r ∧ q*r-s*v < s+q
  obtain ⟨hr,hlo,hhi⟩ := SquareGroupedArithmetic.rounding_bounds (2*s) m (by omega) hm
  change r ≤ m*m at hr
  change 2*s*m*m ≤ (2*s+(2*m-2))*r at hlo
  change (2*s+(2*m-2))*r < 2*s*m*m+(2*s+(2*m-2)) at hhi
  have hq : 2*m-2=2*q := by dsimp [q]; omega
  have hD : (2*s+(2*m-2))*r=2*((s+q)*r) := by rw [hq]; ring
  have ha : 2*s*m*m=2*(s*m*m) := by ring
  rw [hD,ha] at hlo hhi
  rw [hq] at hhi
  have H : s*v+s*r=s*m*m := by
    dsimp [v]
    rw [← Nat.mul_add,Nat.sub_add_cancel hr]
    ring
  have HD : (s+q)*r=s*r+q*r := by ring
  exact ⟨hr,by omega,by omega,by omega,by omega⟩

/-- Every block count differs from the common rational average by
less than one below and less than three above, including terminal. -/
theorem mark_bounds (s q r v i : ℕ) (hq : 0 < q) (hsq : s ≤ q) (hi : i < s)
    (ht : s*v ≤ q*r) (hδ : q*r-s*v < s+q) :
    let f : ℚ := (v:ℚ)/q
    f-1 < (marksAt s q r v i:ℚ) ∧
      (marksAt s q r v i:ℚ) < f+3 := by
  dsimp only
  let k := marksAt s q r v i
  let c := halfCarry s q v i
  let c' := halfCarry s q v (i+1)
  let δ := if i+1=s then q*r-s*v else 0
  have h := transition s q r v i hq hi ht
  change q*k+c'=v+c+δ at h
  have hδ' : δ < 2*q := by dsimp [δ]; split <;> omega
  have hc : c < q := carry_lt s q v i hq
  have hc' : c' < q := carry_lt s q v (i+1) hq
  have H : (q:ℚ)*k+c'=(v:ℚ)+c+δ := by exact_mod_cast h
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hc₁ : (c:ℚ) < q := by exact_mod_cast hc
  have hc₂ : (c':ℚ) < q := by exact_mod_cast hc'
  have hδ₂ : (δ:ℚ) < 2*(q:ℚ) := by exact_mod_cast hδ'
  have hc0 : (0:ℚ) ≤ c := by positivity
  have hc0' : (0:ℚ) ≤ c' := by positivity
  have hδ0 : (0:ℚ) ≤ δ := by positivity
  change (v:ℚ)/q-1 < (k:ℚ) ∧ (k:ℚ) < (v:ℚ)/q+3
  constructor
  · have h₁ : (v:ℚ) < ((k:ℚ)+1)*q := by linarith
    have h₂ := (div_lt_iff₀ hq').mpr h₁
    linarith
  · have h₁ : ((k:ℚ)-3)*q < v := by linarith
    have h₂ := (lt_div_iff₀ hq').mpr h₁
    linarith

/-! Pack a half-carry using actual group multiplicities in Fin 6. -/

abbrev Pack := Fin 6 → ℕ

def weight (P : Pack) : ℕ := ∑ j : Fin 6,(j.val+1)*P j
def collision (P : Pack) : ℕ := ∑ j : Fin 6,(j.val+1)*j.val*P j

def rem4 (i : Fin 6) : Pack :=
  (![![0,0,0,0,0,0],![0,1,0,0,0,0],![0,2,0,0,0,0],
     ![0,0,1,0,0,0],![0,1,1,0,0,0],![0,2,1,0,0,0]] : Fin 6 → Pack) i

def rem5 (i : Fin 10) : Pack :=
  (![![0,0,0,0,0,0],![0,1,0,0,0,0],![0,2,0,0,0,0],
     ![0,0,1,0,0,0],![0,1,1,0,0,0],![0,2,1,0,0,0],
     ![0,0,0,1,0,0],![0,1,0,1,0,0],![0,2,0,1,0,0],
     ![0,0,1,1,0,0]] : Fin 10 → Pack) i

structure Packed (P : Pack) (c G : ℕ) : Prop where
  zero : P 0=0
  bound : ∀ j : Fin 6,0 < P j → j.val+1 ≤ G
  carry : collision P=2*c

def pack4 (c : ℕ) : Pack := fun j =>
  rem4 ⟨c%6,by omega⟩ j+(if j=3 then c/6 else 0)

def pack5 (c : ℕ) : Pack := fun j =>
  rem5 ⟨c%10,by omega⟩ j+(if j=4 then c/10 else 0)

theorem rem4_ok (i : Fin 6) :
    Packed (rem4 i) i.val 4 ∧ 3*weight (rem4 i) ≤ 2*i.val+11 := by
  fin_cases i <;> constructor
  all_goals first | (constructor <;> decide) | decide

theorem rem5_ok (i : Fin 10) :
    Packed (rem5 i) i.val 5 ∧ 4*weight (rem5 i) ≤ 2*i.val+18 := by
  fin_cases i <;> constructor
  all_goals first | (constructor <;> decide) | decide

theorem weight_add (P : Pack) (g : Fin 6) (n : ℕ) :
    weight (fun j => P j+(if j=g then n else 0))=weight P+(g.val+1)*n := by
  unfold weight
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  simp [mul_ite]

theorem collision_add (P : Pack) (g : Fin 6) (n : ℕ) :
    collision (fun j => P j+(if j=g then n else 0))=
      collision P+(g.val+1)*g.val*n := by
  unfold collision
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  simp [mul_ite]

theorem pack4_ok (c : ℕ) : Packed (pack4 c) c 4 ∧ 3*weight (pack4 c) ≤ 2*c+11 := by
  let i : Fin 6 := ⟨c%6,by omega⟩
  obtain ⟨h,hb⟩ := rem4_ok i
  have hdiv : c=i.val+6*(c/6) := by dsimp [i]; omega
  constructor
  · refine ⟨?_,?_,?_⟩
    · change rem4 i 0+(if (0:Fin 6)=3 then c/6 else 0)=0
      rw [h.zero]
      simp
    · intro j hj
      change 0 < rem4 i j+(if j=3 then c/6 else 0) at hj
      by_cases he : j=3
      · subst j; decide
      · rw [if_neg he,add_zero] at hj
        exact h.bound j hj
    · change collision (fun j => rem4 i j+(if j=3 then c/6 else 0))=2*c
      rw [collision_add,h.carry]
      norm_num
      omega
  · change 3*weight (fun j => rem4 i j+(if j=3 then c/6 else 0)) ≤ 2*c+11
    rw [weight_add]
    norm_num
    omega

theorem pack5_ok (c : ℕ) : Packed (pack5 c) c 5 ∧ 4*weight (pack5 c) ≤ 2*c+18 := by
  let i : Fin 10 := ⟨c%10,by omega⟩
  obtain ⟨h,hb⟩ := rem5_ok i
  have hdiv : c=i.val+10*(c/10) := by dsimp [i]; omega
  constructor
  · refine ⟨?_,?_,?_⟩
    · change rem5 i 0+(if (0:Fin 6)=4 then c/10 else 0)=0
      rw [h.zero]
      simp
    · intro j hj
      change 0 < rem5 i j+(if j=4 then c/10 else 0) at hj
      by_cases he : j=4
      · subst j; decide
      · rw [if_neg he,add_zero] at hj
        exact h.bound j hj
    · change collision (fun j => rem5 i j+(if j=4 then c/10 else 0))=2*c
      rw [collision_add,h.carry]
      norm_num
      omega
  · change 4*weight (fun j => rem5 i j+(if j=4 then c/10 else 0)) ≤ 2*c+18
    rw [weight_add]
    norm_num
    omega

theorem pack4_zero : pack4 0=fun _ => 0 := by
  funext j
  fin_cases j <;> decide

theorem pack5_zero : pack5 0=fun _ => 0 := by
  funext j
  fin_cases j <;> decide

/-- Sum over the genuine nonsingleton group sizes; the omitted size
one contributes zero. -/
theorem sum_large (f : Fin 6 → ℕ) (h0 : f 0=0) :
    (∑ j : Large,f j.val)=∑ j : Fin 6,f j := by
  classical
  have H := Fintype.sum_subtype_add_sum_subtype
    (fun j : Fin 6 => 2 ≤ j.val+1) f
  have hz : (∑ j : {j : Fin 6 // ¬2 ≤ j.val+1},f j.val)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val=0 := Fin.ext (by have hp := j.property; omega)
    rw [hj,h0]
  rw [hz,add_zero] at H
  exact H

def countsOf (s q r v : ℕ) (P : ℕ → Pack) : Counts s :=
  fun i j => P (halfCarry s q v i.val) j+
    (if j=0 then marksAt s q r v i.val-weight (P (halfCarry s q v i.val)) else 0)

/-- Exact own count after padding by size-one groups. -/
theorem marks_eq (s q r v : ℕ) (P : ℕ → Pack) (i : Fin s)
    (hfit : weight (P (halfCarry s q v i.val)) ≤ marksAt s q r v i.val) :
    marks (countsOf s q r v P) i=marksAt s q r v i.val := by
  change weight (fun j => P (halfCarry s q v i.val) j+
    (if j=0 then marksAt s q r v i.val-weight (P (halfCarry s q v i.val)) else 0))=_
  rw [weight_add]
  norm_num
  omega

theorem incoming_eq (s q r v : ℕ) (P : ℕ → Pack) (G : ℕ)
    (hP : ∀ c,Packed (P c) c G) (i : Fin s) :
    incoming (countsOf s q r v P) i=2*halfCarry s q v i.val := by
  change collision (fun j => P (halfCarry s q v i.val) j+
    (if j=0 then marksAt s q r v i.val-weight (P (halfCarry s q v i.val)) else 0))=_
  rw [collision_add,(hP _).carry]
  norm_num

theorem outgoing_eq (s q r v : ℕ) (P : ℕ → Pack) (G : ℕ)
    (hP : ∀ c,Packed (P c) c G) (h0 : P 0=fun _ => 0) (i : Fin s) :
    nextSize (countsOf s q r v P) i=weight (P (halfCarry s q v (i.val+1))) ∧
    nextCarry (countsOf s q r v P) i=2*halfCarry s q v (i.val+1) := by
  classical
  by_cases hi : i.val+1 < s
  · constructor
    · unfold nextSize
      rw [dif_pos hi]
      unfold countsOf
      have hz (j : Large) : j.val≠0 := by
        intro h; have H := j.property; rw [h] at H; omega
      simp only [hz,if_false,add_zero]
      exact sum_large (fun j : Fin 6 => (j.val+1)*P (halfCarry s q v (i.val+1)) j)
        (by simp [(hP _).zero])
    · unfold nextCarry
      rw [dif_pos hi]
      unfold countsOf
      have hz (j : Large) : j.val≠0 := by
        intro h; have H := j.property; rw [h] at H; omega
      simp only [hz,if_false,add_zero]
      calc
        _ = collision (P (halfCarry s q v (i.val+1))) :=
          sum_large (fun j : Fin 6 => (j.val+1)*j.val*P (halfCarry s q v (i.val+1)) j)
            (by simp)
        _ = _ := (hP _).carry
  · have hc : halfCarry s q v (i.val+1)=0 := by simp [halfCarry,hi]
    simp [nextSize,nextCarry,hi,hc,h0,weight]

theorem boundsOf (s q r v : ℕ) (P : ℕ → Pack) (G : ℕ)
    (hG : 1 ≤ G) (hP : ∀ c,Packed (P c) c G) (i : Fin s) :
    inBound (countsOf s q r v P) i G ∧ outBound (countsOf s q r v P) i G := by
  constructor
  · intro j hj
    by_cases h : j=0
    · subst j; exact hG
    · apply (hP _).bound
      simpa only [countsOf,if_neg h,add_zero] using hj
  · unfold outBound
    split
    · intro j hj
      have h : j.val≠0 := by
        intro he; have H := j.property; rw [he] at H; omega
      apply (hP _).bound
      simpa only [countsOf,if_neg h,add_zero] using hj
    · trivial


end ResearchVerification.Friedland.SquareH2.EvenFixedAllocation

end

-- ResearchVerification.Friedland.SquareH2.OddFixedAllocation
section



/-! Literal fixed-floor allocation of odd-axis-complete-rank-strata,
sections 6--7. The first block has dimension three, subsequent blocks
have dimension two. The extra parity unit is carried, not a new point.
Reuse the existing pack4/pack5 arithmetic and actual group labels. -/
namespace ResearchVerification.Friedland.SquareH2.OddFixedAllocation

open SquareWidthAnchors EvenCountSchedule EvenFixedAllocation
open scoped Nat BigOperators

def dim (j : ℕ) : ℕ := if j=0 then 0 else 2*j+1
def cumulativeCount (s L r v j : ℕ) : ℕ :=
  if j < s then dim j*v/L else r
def raw (s L v j : ℕ) : ℕ :=
  if j < s then dim j*v%L else 0
def half (s L v j : ℕ) : ℕ :=
  if 0 < j ∧ j < s then (raw s L v j+v%2)/2 else 0
def marksAt (s L r v i : ℕ) : ℕ :=
  cumulativeCount s L r v (i+1)-cumulativeCount s L r v i

theorem dim_step (i : ℕ) : dim (i+1)=dim i+(if i=0 then 3 else 2) := by
  by_cases h : i=0
  · subst i
    decide
  · have hi : i+1≠0 := by omega
    simp only [dim,if_neg hi,if_neg h]
    omega

theorem prefix_step (s L r v i : ℕ) (hL : 0 < L)
    (ht : (2*s+1)*v ≤ L*r) :
    cumulativeCount s L r v i ≤ cumulativeCount s L r v (i+1) := by
  by_cases hi : i+1 < s
  · have hj : i < s := by omega
    simp only [cumulativeCount,if_pos hi,if_pos hj]
    apply Nat.div_le_div_right
    have h := dim_step i
    exact Nat.mul_le_mul_right v (by omega)
  · by_cases hj : i < s
    · simp only [cumulativeCount,if_pos hj,if_neg hi]
      have hd : dim i ≤ 2*s+1 := by unfold dim; split <;> omega
      have H := (Nat.mul_le_mul_right v hd).trans ht
      have hdiv := Nat.mod_add_div (dim i*v) L
      by_contra! hn
      have HH := mul_lt_mul_of_pos_left hn hL
      omega
    · simp [cumulativeCount,hi,hj]

theorem raw_lt (s L v i : ℕ) (hL : 0 < L) : raw s L v i < L := by
  unfold raw
  split
  · exact Nat.mod_lt _ hL
  · exact hL

theorem raw_relation (s L r v j : ℕ) (hs : 0 < s) (hj : j ≤ s)
    (ht : (2*s+1)*v ≤ L*r) :
    L*cumulativeCount s L r v j+raw s L v j=
      dim j*v+(if j=s then L*r-(2*s+1)*v else 0) := by
  by_cases h : j < s
  · have hne : j≠s := by omega
    simp only [cumulativeCount,raw,if_pos h,if_neg hne,add_zero]
    simpa only [add_comm] using Nat.mod_add_div (dim j*v) L
  · have he : j=s := by omega
    subst j
    simp only [cumulativeCount,raw,lt_irrefl,if_false,if_true,add_zero,dim,if_neg (Nat.ne_of_gt hs)]
    omega

theorem raw_parity (s L v j : ℕ) (hj : 0 < j) (hj' : j < s) (hL : L%2=0) :
    raw s L v j%2=v%2 := by
  have H := Nat.mod_add_div (dim j*v) L
  have hd : dim j%2=1 := by simp [dim, Nat.ne_of_gt hj]
  have hmod : (dim j*v)%2=v%2 := by
    rw [Nat.mul_mod,hd,one_mul,Nat.mod_mod]
  have hprod : (L*((dim j*v)/L))%2=0 := by
    rw [Nat.mul_mod,hL,zero_mul,Nat.zero_mod]
  have H' := congrArg (fun n : ℕ=>n%2) H
  rw [Nat.add_mod,hprod,hmod] at H'
  simp only [add_zero,Nat.mod_mod] at H'
  simpa [raw,hj'] using H'

theorem half_le (s L v j : ℕ) (hL : 0 < L) (he : L%2=0) :
    2*half s L v j ≤ L := by
  unfold half
  split
  · have H := raw_lt s L v j hL
    omega
  · omega

theorem carry_relation (s L r v j : ℕ) (hs : 0 < s) (hj : j ≤ s)
    (ht : (2*s+1)*v ≤ L*r) (he : L%2=0) :
    L*cumulativeCount s L r v j+2*half s L v j=
      dim j*v+(if j=0 then 0 else if j=s then L*r-(2*s+1)*v else v%2) := by
  have H := raw_relation s L r v j hs hj ht
  by_cases h0 : j=0
  · subst j
    simp [cumulativeCount,half,dim,hs]
  · by_cases hS : j=s
    · subst j
      simpa [half,raw,dim,Nat.ne_of_gt hs] using H
    · have hj' : j < s := by omega
      have hp := raw_parity s L v j (by omega) hj' he
      simp only [half,if_pos (show 0 < j ∧ j < s from ⟨by omega,hj'⟩),
        if_neg h0,if_neg hS] at ⊢
      simp only [if_neg hS,add_zero] at H
      omega

theorem transition (s L r v i : ℕ) (hs : 1 < s) (hL : 0 < L)
    (hi : i < s) (ht : (2*s+1)*v ≤ L*r) (he : L%2=0)
    (hpar : (L*r-(2*s+1)*v)%2=v%2) :
    (if i=0 then 3 else 2)*v+2*half s L v i ≤
      L*marksAt s L r v i+2*half s L v (i+1) := by
  have h0 := carry_relation s L r v i (by omega) (by omega) ht he
  have h1 := carry_relation s L r v (i+1) (by omega) (by omega) ht he
  have hp := prefix_step s L r v i hL ht
  have hk : cumulativeCount s L r v i+marksAt s L r v i=cumulativeCount s L r v (i+1) := by
    unfold marksAt
    omega
  have H := congrArg (fun x : ℕ=>L*x) hk
  rw [Nat.mul_add] at H
  have hd : dim (i+1)*v=dim i*v+(if i=0 then 3 else 2)*v := by
    rw [dim_step,Nat.add_mul]
  rw [hd] at h1
  have hσ : v%2 ≤ L*r-(2*s+1)*v := by omega
  let δ (j : ℕ) : ℕ :=
    if j=0 then 0 else if j=s then L*r-(2*s+1)*v else v%2
  change L*cumulativeCount s L r v i+2*half s L v i=dim i*v+δ i at h0
  change L*cumulativeCount s L r v (i+1)+2*half s L v (i+1)=
    dim i*v+(if i=0 then 3 else 2)*v+δ (i+1) at h1
  change L*cumulativeCount s L r v i+L*marksAt s L r v i=
    L*cumulativeCount s L r v (i+1) at H
  have hδ : δ i ≤ δ (i+1) := by
    by_cases hz : i=0
    · simp [δ,hz]
    · have hi' : i≠s := by omega
      have hj : i+1≠0 := by omega
      simp only [δ,if_neg hz,if_neg hi',if_neg hj]
      split
      · exact hσ
      · exact le_rfl
  omega

private theorem sum_diffs (s : ℕ) (N : ℕ → ℕ) (h : ∀ i,N i ≤ N (i+1)) :
    (∑ i : Fin s, (N (i.val+1)-N i.val))=N s-N 0 := by
  induction s generalizing N with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    have H := ih (fun j=>N (j+1)) (fun j=>h (j+1))
    change N 1-N 0+(∑ i : Fin s, (N (i.val+1+1)-N (i.val+1)))=N (s+1)-N 0
    rw [H]
    have hm : Monotone N := monotone_nat_of_le_succ h
    have hh : N 1 ≤ N (s+1) := hm (by omega)
    have h0 : N 0 ≤ N 1 := h 0
    change N 1-N 0+(N (s+1)-N 1)=N (s+1)-N 0
    omega

theorem sum_marks (s L r v : ℕ) (hs : 0 < s) (hL : 0 < L)
    (ht : (2*s+1)*v ≤ L*r) :
    (∑ i : Fin s,marksAt s L r v i.val)=r := by
  unfold marksAt
  rw [sum_diffs s (cumulativeCount s L r v) (fun i=>prefix_step s L r v i hL ht)]
  simp [cumulativeCount,dim,hs]

/-- Exact pair count bounds, including the rounded terminal count.
The raw (not parity-adjusted) remainder supplies the strict inequalities. -/
theorem pair_mark_bounds (s L r v i : ℕ) (hs : 1 < s) (hL : 0 < L)
    (hi : 0 < i) (hi' : i < s)
    (ht : (2*s+1)*v ≤ L*r) (hσ : L*r-(2*s+1)*v < 2*L) :
    let f : ℚ := 2*(v:ℚ)/L
    f-1 < (marksAt s L r v i:ℚ) ∧ (marksAt s L r v i:ℚ) < f+3 := by
  dsimp only
  let k := marksAt s L r v i
  let c := raw s L v i
  let c' := raw s L v (i+1)
  let δ := if i+1=s then L*r-(2*s+1)*v else 0
  have h0 := raw_relation s L r v i (by omega) (by omega) ht
  have h1 := raw_relation s L r v (i+1) (by omega) (by omega) ht
  have hp := prefix_step s L r v i hL ht
  have hk : cumulativeCount s L r v i+k=cumulativeCount s L r v (i+1) := by
    dsimp [k,marksAt]
    omega
  have H := congrArg (fun x : ℕ=>L*x) hk
  rw [Nat.mul_add] at H
  have hd : dim (i+1)*v=dim i*v+2*v := by
    rw [dim_step,if_neg (Nat.ne_of_gt hi),Nat.add_mul]
  rw [hd] at h1
  rw [if_neg (show i≠s by omega),add_zero] at h0
  change L*cumulativeCount s L r v (i+1)+c'=dim i*v+2*v+δ at h1
  change L*cumulativeCount s L r v i+c=dim i*v at h0
  have he : L*k+c'=2*v+c+δ := by omega
  have hδ : δ < 2*L := by dsimp [δ]; split <;> omega
  have hc : c < L := raw_lt s L v i hL
  have hc' : c' < L := raw_lt s L v (i+1) hL
  have he' : (L:ℚ)*k+c'=2*(v:ℚ)+c+δ := by exact_mod_cast he
  have hL' : (0:ℚ) < L := by exact_mod_cast hL
  have hδ' : (δ:ℚ) < 2*(L:ℚ) := by exact_mod_cast hδ
  have hc₁ : (c:ℚ) < L := by exact_mod_cast hc
  have hc₂ : (c':ℚ) < L := by exact_mod_cast hc'
  have hc0 : (0:ℚ) ≤ c := by positivity
  have hc0' : (0:ℚ) ≤ c' := by positivity
  have hδ0 : (0:ℚ) ≤ δ := by positivity
  constructor
  · have H₁ : 2*(v:ℚ) < ((k:ℚ)+1)*L := by linarith
    have H₂ := (div_lt_iff₀ hL').mpr H₁
    linarith
  · have H₁ : ((k:ℚ)-3)*L < 2*(v:ℚ) := by linarith
    have H₂ := (lt_div_iff₀ hL').mpr H₁
    linarith

theorem head_mark_bounds (s L r v : ℕ) (hs : 1 < s) (hL : 0 < L) :
    (3*(v:ℚ)/L-1) < (marksAt s L r v 0:ℚ) ∧
      (marksAt s L r v 0:ℚ) ≤ 3*(v:ℚ)/L := by
  have hk : marksAt s L r v 0=3*v/L := by
    simp [marksAt,cumulativeCount,dim,show 0 < s by omega,hs]
  have H := Nat.mod_add_div (3*v) L
  have hr := Nat.mod_lt (3*v) hL
  rw [hk]
  have H' : ((3*v%L:ℕ):ℚ)+(L:ℚ)*((3*v/L:ℕ):ℚ)=3*(v:ℚ) := by
    exact_mod_cast H
  have hr' : ((3*v%L:ℕ):ℚ) < L := by exact_mod_cast hr
  have hL' : (0:ℚ) < L := by exact_mod_cast hL
  constructor
  · have hh : 3*(v:ℚ) < (((3*v/L:ℕ):ℚ)+1)*L := by linarith
    have h := (div_lt_iff₀ hL').mpr hh
    linarith
  · apply (le_div_iff₀ hL').mpr
    have h0 : (0:ℚ) ≤ ((3*v%L:ℕ):ℚ) := by positivity
    linarith

def countsOf (s L r v : ℕ) (P : ℕ → Pack) : Counts s :=
  fun i j=>P (half s L v i.val) j+
    (if j=0 then marksAt s L r v i.val-weight (P (half s L v i.val)) else 0)

theorem marks_eq (s L r v : ℕ) (P : ℕ → Pack) (i : Fin s)
    (hfit : weight (P (half s L v i.val)) ≤ marksAt s L r v i.val) :
    marks (countsOf s L r v P) i=marksAt s L r v i.val := by
  change weight (fun j=>P (half s L v i.val) j+
    (if j=0 then marksAt s L r v i.val-weight (P (half s L v i.val)) else 0))=_
  rw [weight_add]
  norm_num
  omega

theorem incoming_eq (s L r v : ℕ) (P : ℕ → Pack) (G : ℕ)
    (hP : ∀ c,Packed (P c) c G) (i : Fin s) :
    incoming (countsOf s L r v P) i=2*half s L v i.val := by
  change collision (fun j=>P (half s L v i.val) j+
    (if j=0 then marksAt s L r v i.val-weight (P (half s L v i.val)) else 0))=_
  rw [collision_add,(hP _).carry]
  norm_num

theorem outgoing_eq (s L r v : ℕ) (P : ℕ → Pack) (G : ℕ)
    (hP : ∀ c,Packed (P c) c G) (h0 : P 0=fun _=>0) (i : Fin s) :
    nextSize (countsOf s L r v P) i=weight (P (half s L v (i.val+1))) ∧
    nextCarry (countsOf s L r v P) i=2*half s L v (i.val+1) := by
  classical
  by_cases hi : i.val+1 < s
  · constructor
    · unfold nextSize
      rw [dif_pos hi]
      unfold countsOf
      have hz (j : Large) : j.val≠0 := by
        intro h; have H := j.property; rw [h] at H; omega
      simp only [hz,if_false,add_zero]
      exact sum_large (fun j : Fin 6 => (j.val+1)*P (half s L v (i.val+1)) j)
        (by simp [(hP _).zero])
    · unfold nextCarry
      rw [dif_pos hi]
      unfold countsOf
      have hz (j : Large) : j.val≠0 := by
        intro h; have H := j.property; rw [h] at H; omega
      simp only [hz,if_false,add_zero]
      calc
        _ = collision (P (half s L v (i.val+1))) :=
          sum_large (fun j : Fin 6 => (j.val+1)*j.val*P (half s L v (i.val+1)) j)
            (by simp)
        _ = _ := (hP _).carry
  · have hc : half s L v (i.val+1)=0 := by simp [half,hi]
    simp [nextSize,nextCarry,hi,hc,h0,weight]

theorem boundsOf (s L r v : ℕ) (P : ℕ → Pack) (G : ℕ)
    (hG : 1 ≤ G) (hP : ∀ c,Packed (P c) c G) (i : Fin s) :
    inBound (countsOf s L r v P) i G ∧ outBound (countsOf s L r v P) i G := by
  constructor
  · intro j hj
    by_cases h : j=0
    · subst j; exact hG
    · apply (hP _).bound
      simpa only [countsOf,if_neg h,add_zero] using hj
  · unfold outBound
    split
    · intro j hj
      have h : j.val≠0 := by
        intro he; have H := j.property; rw [he] at H; omega
      apply (hP _).bound
      simpa only [countsOf,if_neg h,add_zero] using hj
    · trivial

theorem head_singleton (s L r v : ℕ) (hs : 0 < s) (P : ℕ → Pack)
    (h0 : P 0=fun _=>0) :
    inBound (countsOf s L r v P) ⟨0,hs⟩ 1 := by
  intro j hj
  have H : half s L v 0=0 := by simp [half]
  by_cases he : j=0
  · subst j; decide
  · have hz : countsOf s L r v P ⟨0,hs⟩ j=0 := by
      simp [countsOf,H,h0,he]
    omega

/-- Same head and pair witness construction as the finite schedule
dispatch, now accepting the actual symbolic counts directly. -/
theorem bounded_of_counts {s : ℕ} (hT : OddHeadScheduleIntegration.NormalizedOvermark)
    (C : Counts s) (m : ℕ) (hs : 0 < s) (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (hr : (∑ i,marks C i)=expected (2*s+1) m)
    (G H₀ H : ℕ) (hh : OddCountSchedule.headNumeric C m ⟨0,hs⟩ G H₀)
    (hp : ∀ i : Fin s,0 < i.val → OddCountSchedule.pairNumeric C m i G G H) :
    BoundedSquare (2*s+1) m := by
  classical
  have ht : Nat.card (ScheduleLabelRealization.Points (size C))=expected (2*s+1) m := by
    rw [total_count]
    exact hr
  apply OddPairScheduleRealization.bounded_of_head (EvenCountSchedule.owner C)
    (size C) m ha hm ht
    (OddHeadScheduleIntegration.local_head hT (EvenCountSchedule.owner C)
      (size C) m ha hm ht (OddHeadScheduleIntegration.numeric_head C m hs G H₀ hh))
  intro i hi
  exact OddCountSchedule.actual_pair_gate C m i G G H (hp i hi)


end ResearchVerification.Friedland.SquareH2.OddFixedAllocation

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionHeadGap
section


/-! Arithmetic exclusion of the six-width/eight-mark overmark boundary.
No finite schedules or geometric rank certificates are imported. -/
namespace ResearchVerification.Friedland.SquareH2.HeadGap

open scoped BigOperators

/-- Sum the actual adjacent carry inequalities. -/
theorem tail_budget (n : ℕ) (k S : ℕ → ℤ) (v L : ℤ)
    (h : ∀ i : ℕ, i<n → 2*v+S i ≤ k i*L+S (i+1)) :
    2*(n:ℤ)*v+S 0 ≤ (∑ i ∈ Finset.range n,k i)*L+S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hq := h n (by omega)
    rw [Finset.sum_range_succ,Nat.cast_succ]
    nlinarith only [hp,hq]

/-- The head is not allowed to spend more than the total rank budget
after every pair block has received its necessary capacity.
The hypotheses are the exact ceiling inequalities and the summed
pair carry inequality; no hypothesis on a chosen finite schedule. -/
theorem head_gap (a m r k : ℤ)
    (ha : 6 ≤ a) (ham : a ≤ m) (hr : 0 ≤ r)
    (hrlow : a*m*m ≤ (a+2*m-2)*r)
    (hrhigh : (a+2*m-2)*r < a*m*m+(a+2*m-2))
    (hbudget : k*(2*m-2) ≤ r*(2*m-2)-(a-3)*(m*m-r)) :
    a-5 ≤ 3*m-2*k := by
  have h3 : a*m ≤ 3*r := by
    by_contra! hh
    have hm : 0 < m := by omega
    have hD : a+2*m-2 ≤ 3*m := by omega
    have hmul := mul_le_mul_of_nonneg_right hD hr
    have hstrict := mul_lt_mul_of_pos_right hh hm
    nlinarith only [hrlow,hmul,hstrict]
  have hb : 3*r-3*m-((a+2*m-2)*r-a*m*m) ≤
      (3*m-2*k)*(m-1) := by
    nlinarith only [hbudget]
  have hm4 : 0 < m - 4 := by omega
  have hg : (a-6)*(m-1)<(3*m-2*k)*(m-1) := by
    nlinarith only [h3,hb,hrhigh,hm4]
  by_contra! hh
  have hp : 3*m-2*k ≤ a-6 := by omega
  exact (not_le_of_gt hg) (mul_le_mul_of_nonneg_right hp (by omega))

/-- A complete chain with one triple head and n pair blocks supplies
the required bound. The tail starts at the outgoing head carry;
its terminal carry is zero. -/
theorem head_gap_of_chain (n : ℕ) (m r k : ℤ) (marks carry : ℕ → ℤ)
    (ha : 15 ≤ 2*(n:ℤ)+3) (ham : 2*(n:ℤ)+3 ≤ m)
    (hr : 0≤r)
    (hrlow : (2*(n:ℤ)+3)*m*m ≤ (2*(n:ℤ)+3+2*m-2)*r)
    (hrhigh : (2*(n:ℤ)+3+2*m-2)*r <
      (2*(n:ℤ)+3)*m*m+(2*(n:ℤ)+3+2*m-2))
    (htotal : k+(∑ i ∈ Finset.range n,marks i)=r)
    (hstart : 0≤carry 0) (hend : carry n=0)
    (h : ∀ i<n, 2*(m*m-r)+carry i ≤ marks i*(2*m-2)+carry (i+1)) :
    3*m-2*k ≥ 2*(n:ℤ)-2 := by
  have ht := tail_budget n marks carry (m*m-r) (2*m-2) h
  rw [hend,add_zero] at ht
  have hm := congrArg (fun x : ℤ => x*(2*m-2)) htotal
  have hb : k*(2*m-2) ≤
      r*(2*m-2)-(2*(n:ℤ)+3-3)*(m*m-r) := by
    nlinarith only [ht,hm,hstart]
  have hg := head_gap (2*(n:ℤ)+3) m r k
    (by omega) ham hr hrlow hrhigh hb
  omega

end ResearchVerification.Friedland.SquareH2.HeadGap

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionValidHeadGap
section




/-! Exact adapter from the old Valid schedule to the new head gap.
The first import is staged from submission-kernel/HeadGap.lean.
This file is an uncompiled integration candidate. -/
namespace ResearchVerification.Friedland.SquareH2.ValidHeadGap

open SquareWidthAnchors EvenCountSchedule OddCountSchedule
open scoped BigOperators

theorem nextCarry_succ {n : ℕ} (C : Counts (n+1)) (i : Fin n) :
    nextCarry C i.castSucc=incoming C i.succ := by
  classical
  have hi : i.castSucc.val+1 < n+1 := by
    change i.val+1 < n+1
    have H := i.isLt
    omega
  unfold nextCarry
  rw [dif_pos hi]
  change (∑ j : Large,(j.val.val+1)*j.val.val*C i.succ j.val) =
    ∑ j : Fin 6,(j.val+1)*j.val*C i.succ j
  exact EvenFixedAllocation.sum_large (fun j : Fin 6 =>
    (j.val+1)*j.val*C i.succ j) (by
      change (0+1)*0*C i.succ 0=0
      simp)

theorem nextCarry_last {n : ℕ} (C : Counts (n+1)) :
    nextCarry C (Fin.last n)=0 := by
  simp [nextCarry]

theorem tail_sum {n : ℕ} (C : Counts (n+1)) :
    (∑ i : Fin n,nextCarry C i.succ)+nextCarry C 0 =
      ∑ i : Fin n,incoming C i.succ := by
  calc
    _ = ∑ i : Fin (n+1),nextCarry C i := by
      rw [Fin.sum_univ_succ]
      ac_rfl
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp only [nextCarry_last,add_zero,nextCarry_succ]

/-- Every valid schedule, irrespective of its encoded rows, avoids
the exceptional overmark boundary. -/
theorem valid_head_gap (s m : ℕ) (hs : 0 < s)
    (ha : 15 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : Valid s m hs rows) :
    2*s+1-5+2*marks (counts s rows) ⟨0,hs⟩ ≤ 3*m := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n,s=n+1 := ⟨s-1,by omega⟩
  let C := counts (n+1) rows
  let a := 2*(n+1)+1
  let r := expected a m
  let L := 2*m-2
  let v := m*m-r
  let k := marks C 0
  have htotal : k+(∑ i : Fin n,marks C i.succ)=r := by
    have H := h.1
    change (∑ i,marks C i)=r at H
    rw [Fin.sum_univ_succ] at H
    exact H
  have hp (i : Fin n) :
      2*v+incoming C i.succ ≤ marks C i.succ*L+nextCarry C i.succ := by
    have H := h.2.2 i.succ (by simp)
    exact H.2.2.2.2.2.1
  have hsum : (∑ i : Fin n, (2*v+incoming C i.succ)) ≤
      (∑ i : Fin n, (marks C i.succ*L+nextCarry C i.succ)) :=
    Finset.sum_le_sum (fun i _ => hp i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul] at hsum
  have ht := tail_sum C
  have hprod := congrArg (fun x : ℕ => x*L) htotal
  rw [Nat.add_mul] at hprod
  obtain ⟨hr,hrlow,hrhigh⟩ := SquareGroupedArithmetic.rounding_bounds a m
    (by dsimp [a]; omega) hm
  change r ≤ m*m at hr
  change a*m*m ≤ (a+L)*r at hrlow
  change (a+L)*r < a*m*m+(a+L) at hrhigh
  have hb : k*L+2*n*v ≤ r*L := by
    nlinarith only [hsum,ht,hprod,Nat.zero_le (nextCarry C 0)]
  have hL : (L:ℤ)=2*(m:ℤ)-2 := by
    simp only [L,Nat.cast_sub (show 2  ≤  2*m by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hv : (v:ℤ)=(m:ℤ)^2-r := by
    simp only [v,Nat.cast_sub hr,Nat.cast_mul,pow_two]
  have hbc : (k:ℤ)*L+2*(n:ℤ)*v ≤ (r:ℤ)*L := by exact_mod_cast hb
  rw [hL,hv,pow_two] at hbc
  have hlo : (a:ℤ)*m*m ≤ ((a:ℤ)+L)*r := by exact_mod_cast hrlow
  have hhi : ((a:ℤ)+L)*r<(a:ℤ)*m*m+((a:ℤ)+L) := by exact_mod_cast hrhigh
  rw [hL, ← add_sub_assoc] at hlo hhi
  have haeq : (a:ℤ)-3=2*(n:ℤ) := by dsimp [a]; ring
  have hbudget : (k:ℤ)*(2*m-2) ≤ (r:ℤ)*(2*m-2)-((a:ℤ)-3)*((m:ℤ)*m-r) := by
    rw [haeq]
    nlinarith only [hbc]
  have hg := HeadGap.head_gap (a:ℤ) (m:ℤ) (r:ℤ) (k:ℤ)
    (by dsimp [a]; omega) (by exact_mod_cast hm)
    (by positivity) hlo hhi hbudget
  have hcast : ((a-5:ℕ):ℤ)=(a:ℤ)-5 := by
    rw [Nat.cast_sub (by dsimp [a]; omega),Nat.cast_ofNat]
  have hfinal : (((a-5:ℕ):ℤ))+2*(k:ℤ) ≤ 3*(m:ℤ) := by rw [hcast]; omega
  exact_mod_cast hfinal

end ResearchVerification.Friedland.SquareH2.ValidHeadGap

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedHead
section



/-! Restricted triple head geometry, using only the singleton-anchor
range 2*(m+d)+3 ≤ 3*m. No exceptional h=6 input is needed.
Adapted from the actual retained local_head proof, with all labels,
matrix entries and the original minrank detector unchanged. -/
namespace ResearchVerification.Friedland.SquareH2.RestrictedHead

open Matrix MvPolynomial GroupedPolynomialAssembly
open SquareWidthAnchors ScheduleLabelRealization
open TripleKernelGroupAssembly
open OddHeadScheduleIntegration (HeadGate own_group_injective numeric_head)
open scoped BigOperators Classical

def RestrictedOvermark : Prop :=
  ∀ m d E : ℕ,5 ≤ m → 2*(m+d)+3 ≤ 3*m →
    ∃ s t : Fin m → ℂ,TripleUnmarkedCharts.Good s t ∧
      ∃ u : Param m d E → ℂ,
        min (3*m*m) ((m+d)*(2*m+1)+3*E) ≤ (partialMapData s t u).rank

variable {G : Type} [Fintype G] {n : ℕ}

set_option maxHeartbeats 2500000 in
theorem local_head (hT : RestrictedOvermark) (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*n+1) (hm : 2*n+1 ≤ m)
    (hr : Nat.card (Points g)=expected (2*n+1) m)
    (hg : HeadGate b g (2*n+1) m)
    (hgap : 2*EvenScheduleRealization.k b g 0+3 ≤ 3*m) :
    ∃ v : P (Fin (2*n+1)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        OddPairScheduleRealization.block (owner b g) Sigma.fst
        (code (Points g)) 0).map (eval v)).mulVec := by
  classical
  let a := 2*n+1
  let r := expected a m
  let k := EvenScheduleRealization.k b g 0
  let B := EvenScheduleRealization.B b g 0
  let S := EvenScheduleRealization.Sout b g 0
  let d := k-m
  let E := r-B-k
  let O := OutGroup b g 0
  let L (j : O) := g j.val
  have hk : m ≤ k := hg.own_ge
  have hkd : m+d=k := by dsimp [d]; omega
  have htotal : k+B ≤ r := hg.total
  have hE : m+d+E=r-B := by dsimp [E]; omega
  have hE' : d+E=r-B-m := by omega
  have hcardOwn : Fintype.card (Own b g 0)=k := Nat.card_eq_fintype_card.symm
  have hcardExt : Fintype.card (Rest b g 0)=E := by
    rw [← Nat.card_eq_fintype_card,count_partition b g 0,hr]
    change r-k-B=r-B-k
    omega
  let ek : Marks m d ≃ Own b g 0 := Fintype.equivOfCardEq (by
    simp only [Marks,Fintype.card_sum,Fintype.card_fin,hcardOwn,hkd])
  let ee : Fin E ≃ Rest b g 0 := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcardExt])
  let label : TripleHeadRealization.Labels m d E L ≃ Points g :=
    (ek.sumCongr (ee.sumCongr (Equiv.refl (Σ j : O,Fin (L j))))).trans
      (partition b g 0)
  have hown (p : Marks m d) : owner b g (TripleHeadRealization.own L label p)=0 :=
    own_owner b g 0 (ek p)
  have hout (o : O) (j : Fin (L o)) :
      owner b g (TripleHeadRealization.outgoingLabel L label o j)=1 :=
    out_owner b g 0 ⟨o,j⟩
  have hgroup (o : O) (i j : Fin (L o)) :
      (TripleHeadRealization.outgoingLabel L label o i).1=
        (TripleHeadRealization.outgoingLabel L label o j).1 := rfl
  have hinj : Function.Injective (Sigma.fst ∘ TripleHeadRealization.own L label) := by
    intro p q h
    apply ek.injective
    apply own_group_injective b g hg.singleton
    exact h
  have hcardOut : Fintype.card (Σ j : O, Fin (L j))=B :=
    Nat.card_eq_fintype_card.symm
  have hB : GroupedScheduleCapacity.outgoingCount L=B := by
    rw [← hcardOut,Fintype.card_sigma]
    simp only [GroupedScheduleCapacity.outgoingCount,Fintype.card_fin]
  have hS : GroupedScheduleCapacity.carry L=S := rfl
  obtain ⟨s,t,hgood,u,hu⟩ := hT m d E (by omega) (by rw [hkd]; exact hgap)
  have hRank : 3*m*m-(3*B+S) ≤ (partialMapData s t u).rank := by
    apply (rank_target a m k B S htotal hg.carry
      (SquareGroupedArithmetic.rounding_bounds a m (by omega) hm).1).trans
    simpa only [hkd,E,r] using hu
  have hdet : ∃ (w : Param m d E → ℂ) (y z : ∀ o,Fin (L o) → Fin m → ℂ),
      ∀ F : TripleOwnConormal.Tensor (Fin m),
        GroupedCollisionGlue.Conormal (ownX s t w) (ownY w) (ownZ w) F →
        TripleMinrankOpen.Radial (ext w) F →
        (∀ o,TripleGroupZPivot.Incident
          (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
          (y o) (z o)) → F=0 := by
    rcases hg.gate with hz|⟨G₀,H,hG,hneed,hgate⟩
    · change B=0 at hz
      have hzero : ∀ o,L o=0 := by
        intro o
        have hle := Finset.single_le_sum (f:=L) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ o)
        change L o ≤ GroupedScheduleCapacity.outgoingCount L at hle
        rw [hB,hz] at hle
        omega
      have hSzero : S=0 := by
        rw [← hS]
        simp [GroupedScheduleCapacity.carry,hzero]
      have hfull : 3*m*m ≤ (partialMapData s t u).rank := by
        simpa [hz,hSzero] using hRank
      exact ⟨u,fun _ _ _ => 0,fun _ _ _ => 0,
        fun F ho hp _ => terminal s t u hfull F ho hp⟩
    · obtain ⟨hH,hHm,hbudget,hdisj⟩ := hgate
      change 3*m+2 ≤ r-B at hbudget
      change H*(2*m-H) ≤ r-B ∨
        TripleLowRankCover.budget m H ≤ 2*(r-B-m) ∨
        (4*m-4 ≤ r-B ∧ TripleLowRankCover.budget m H ≤ 3*(r-B-m)) at hdisj
      exact detector s t hgood (by omega) L G₀ B S H hG hB hS
        ⟨u,hRank⟩ hH (by omega) hneed (by rw [hE]; exact hbudget)
        (by simpa only [hE,hE'] using hdisj)
  obtain ⟨w,y,z,hw⟩ := hdet
  exact TripleHeadRealization.realize OddPairScheduleRealization.block
    (owner b g) Sigma.fst (code (Points g)) (OddPairScheduleRealization.head (by omega))
    L label hown hout hgroup (code_injective _) hinj s t w y z hw


/-- The old Valid schedule provides the stronger head range for
every large odd axis. No extra arithmetic certificate is required. -/
theorem bounded_of_valid (hT : RestrictedOvermark) (s m : ℕ) (hs : 0 < s)
    (ha : 15 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : OddCountSchedule.Valid s m hs rows) :
    BoundedSquare (2*s+1) m := by
  classical
  let C := EvenCountSchedule.counts s rows
  let i : Fin s := ⟨0,hs⟩
  have hr := h.1
  have hhead := h.2.1
  have hcard : Nat.card (Points (EvenCountSchedule.size C))=expected (2*s+1) m := by
    rw [EvenCountSchedule.total_count]
    exact hr
  have hgap := ValidHeadGap.valid_head_gap s m hs ha hm rows h
  have hk := (EvenCountSchedule.own_counts C i).1
  have hg : 2*EvenScheduleRealization.k (EvenCountSchedule.owner C)
      (EvenCountSchedule.size C) 0+3 ≤ 3*m := by
    change 2*EvenScheduleRealization.k (EvenCountSchedule.owner C)
      (EvenCountSchedule.size C) i.val+3 ≤ 3*m
    rw [hk]
    change 2*s+1-5+2*EvenCountSchedule.marks C i ≤ 3*m at hgap
    omega
  apply OddCountSchedule.bounded_of_valid_head s m hs (by omega) hm rows h
  exact local_head hT (EvenCountSchedule.owner C) (EvenCountSchedule.size C)
    m (by omega) hm hcard (numeric_head C m hs _ _ hhead) hg


end ResearchVerification.Friedland.SquareH2.RestrictedHead

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRefinedAllocationBridge
section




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
    exact pack_bound R (by dsimp [L] at hh ⊢; omega)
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

end ResearchVerification.Friedland.SquareH2.RefinedAllocationBridge

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionExactAssembly
section





/-! Exact final arithmetic/geometry glue. This file is a source
candidate; the explicit remaining literal and restricted overmark
premises must be discharged before official submission. -/
namespace ResearchVerification.Friedland.SquareH2.ExactAssembly

open SquareWidthAnchors RefinedUniformBands RefinedAllocationBridge
open scoped Nat BigOperators

def near1Band : Band :=
  ⟨32,1,1/3,5/14,1,5,1/2,4,8,10⟩

theorem near1Valid : near1Band.Valid := by decide +kernel

theorem near1Region (a m : ℕ) (ha : 32 ≤ a) (hm : a ≤ m)
    (hl : (1:ℚ)*a ≤ m)
    (hh : (m:ℚ) ≤ (5/4:ℚ)*a) :
    Region near1Band a m 5 := by
  have hA : (32:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨near1Valid,by omega,hm,hA,hl,by norm_num [near1Band],by norm_num [near1Band],?_,?_,
    by norm_num [near1Band],by decide,by norm_num [near1Band],by norm_num [near1Band],
    by norm_num [near1Band],by norm_num [near1Band],by norm_num [near1Band]⟩
  · norm_num [near1Band]
    linarith only [hl]
  · norm_num [near1Band]
    linarith only [hh]

def near2Band : Band :=
  ⟨32,5/4,5/14,2/5,1,5,1/2,4,8,10⟩

theorem near2Valid : near2Band.Valid := by decide +kernel

theorem near2Region (a m : ℕ) (ha : 32 ≤ a) (hm : a ≤ m)
    (hl : (5/4:ℚ)*a ≤ m)
    (hh : (m:ℚ) ≤ (2:ℚ)*a) :
    Region near2Band a m 5 := by
  have hA : (32:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨near2Valid,by omega,hm,hA,hl,by norm_num [near2Band],by norm_num [near2Band],?_,?_,
    by norm_num [near2Band],by decide,by norm_num [near2Band],by norm_num [near2Band],
    by norm_num [near2Band],by norm_num [near2Band],by norm_num [near2Band]⟩
  · norm_num [near2Band]
    linarith only [hl]
  · norm_num [near2Band]
    linarith only [hh]

def farBand : Band :=
  ⟨21,2,2/5,1/2,0,4,2/3,3,6,8⟩

theorem farValid : farBand.Valid := by decide +kernel

theorem farRegion (a m : ℕ) (ha : 21 ≤ a) (hm : a ≤ m)
    (hl : (2:ℚ)*a ≤ m) :
    Region farBand a m 4 := by
  have hA : (21:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨farValid,by omega,hm,hA,hl,by norm_num [farBand],by norm_num [farBand],?_,?_,
    by norm_num [farBand],by decide,by norm_num [farBand],by norm_num [farBand],
    by norm_num [farBand],by norm_num [farBand],by norm_num [farBand]⟩
  · norm_num [farBand]
    linarith only [hl]
  · norm_num [farBand]
    have h : (0:ℚ) ≤ a := by positivity
    linarith only [h]

theorem uniform (hT : RestrictedHead.RestrictedOvermark) :
    CompleteCoverage.UniformInput := by
  intro a m ha hm H
  have hmQ : (a:ℚ) ≤ m := by exact_mod_cast hm
  by_cases hf : 2*a ≤ m
  · have ha21 : 21 ≤ a := by omega
    have hQ : (2:ℚ)*a ≤ m := by exact_mod_cast hf
    exact RefinedAllocationBridge.bounded hT farBand a m 4
      (farRegion a m ha21 hm hQ)
  · have ha32 : 32 ≤ a := by omega
    have hQ : (m:ℚ) ≤ 2*a := by
      exact_mod_cast (show m ≤ 2*a by omega)
    by_cases hN : 4*m ≤ 5*a
    · have hNQ : (4:ℚ)*m ≤ 5*a := by exact_mod_cast hN
      exact RefinedAllocationBridge.bounded hT near1Band a m 5
        (near1Region a m ha32 hm (by linarith only [hmQ]) (by linarith only [hNQ]))
    · have hNQ : (5:ℚ)*a ≤ 4*m := by
        exact_mod_cast (show 5*a ≤ 4*m by omega)
      exact RefinedAllocationBridge.bounded hT near2Band a m 5
        (near2Region a m ha32 hm (by linarith only [hNQ]) hQ)

def scheduledPair (i : ℕ) : ℕ × ℕ :=
  let w := CompactCarry.codes[i]?.getD ⟨0,0,0,0,0,0⟩
  (w.a,w.m)

def alignmentOK (i : ℕ) : Prop :=
  scheduledPair i=CompleteCoverage.scheduled[i]?.getD (0,0) ∧
  ((scheduledPair i).1%2=1 → 15 ≤ (scheduledPair i).1)

instance (i : ℕ) : Decidable (alignmentOK i) := by unfold alignmentOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align0 : ∀ j : Fin 15,alignmentOK (0+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align1 : ∀ j : Fin 15,alignmentOK (15+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align2 : ∀ j : Fin 15,alignmentOK (30+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align3 : ∀ j : Fin 15,alignmentOK (45+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align4 : ∀ j : Fin 15,alignmentOK (60+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align5 : ∀ j : Fin 15,alignmentOK (75+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align6 : ∀ j : Fin 15,alignmentOK (90+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align7 : ∀ j : Fin 15,alignmentOK (105+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align8 : ∀ j : Fin 15,alignmentOK (120+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align9 : ∀ j : Fin 15,alignmentOK (135+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align10 : ∀ j : Fin 15,alignmentOK (150+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align11 : ∀ j : Fin 15,alignmentOK (165+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align12 : ∀ j : Fin 15,alignmentOK (180+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align13 : ∀ j : Fin 15,alignmentOK (195+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align14 : ∀ j : Fin 15,alignmentOK (210+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align15 : ∀ j : Fin 15,alignmentOK (225+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align16 : ∀ j : Fin 15,alignmentOK (240+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align17 : ∀ j : Fin 15,alignmentOK (255+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align18 : ∀ j : Fin 15,alignmentOK (270+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align19 : ∀ j : Fin 15,alignmentOK (285+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align20 : ∀ j : Fin 15,alignmentOK (300+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align21 : ∀ j : Fin 15,alignmentOK (315+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align22 : ∀ j : Fin 15,alignmentOK (330+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align23 : ∀ j : Fin 15,alignmentOK (345+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align24 : ∀ j : Fin 15,alignmentOK (360+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align25 : ∀ j : Fin 15,alignmentOK (375+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align26 : ∀ j : Fin 15,alignmentOK (390+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align27 : ∀ j : Fin 15,alignmentOK (405+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align28 : ∀ j : Fin 15,alignmentOK (420+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align29 : ∀ j : Fin 15,alignmentOK (435+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align30 : ∀ j : Fin 15,alignmentOK (450+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align31 : ∀ j : Fin 15,alignmentOK (465+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align32 : ∀ j : Fin 15,alignmentOK (480+j.val) := by
  decide +kernel

theorem alignment (i : Fin 495) : alignmentOK i.val := by
  let n := i.val
  have hn : n < 495 := i.isLt
  change alignmentOK n
  by_cases h0 : n < 15
  · have H := align0 ⟨n-0,by omega⟩
    change alignmentOK (0+(n-0)) at H
    rwa [show 0+(n-0)=n by omega] at H
  by_cases h1 : n < 30
  · have H := align1 ⟨n-15,by omega⟩
    change alignmentOK (15+(n-15)) at H
    rwa [show 15+(n-15)=n by omega] at H
  by_cases h2 : n < 45
  · have H := align2 ⟨n-30,by omega⟩
    change alignmentOK (30+(n-30)) at H
    rwa [show 30+(n-30)=n by omega] at H
  by_cases h3 : n < 60
  · have H := align3 ⟨n-45,by omega⟩
    change alignmentOK (45+(n-45)) at H
    rwa [show 45+(n-45)=n by omega] at H
  by_cases h4 : n < 75
  · have H := align4 ⟨n-60,by omega⟩
    change alignmentOK (60+(n-60)) at H
    rwa [show 60+(n-60)=n by omega] at H
  by_cases h5 : n < 90
  · have H := align5 ⟨n-75,by omega⟩
    change alignmentOK (75+(n-75)) at H
    rwa [show 75+(n-75)=n by omega] at H
  by_cases h6 : n < 105
  · have H := align6 ⟨n-90,by omega⟩
    change alignmentOK (90+(n-90)) at H
    rwa [show 90+(n-90)=n by omega] at H
  by_cases h7 : n < 120
  · have H := align7 ⟨n-105,by omega⟩
    change alignmentOK (105+(n-105)) at H
    rwa [show 105+(n-105)=n by omega] at H
  by_cases h8 : n < 135
  · have H := align8 ⟨n-120,by omega⟩
    change alignmentOK (120+(n-120)) at H
    rwa [show 120+(n-120)=n by omega] at H
  by_cases h9 : n < 150
  · have H := align9 ⟨n-135,by omega⟩
    change alignmentOK (135+(n-135)) at H
    rwa [show 135+(n-135)=n by omega] at H
  by_cases h10 : n < 165
  · have H := align10 ⟨n-150,by omega⟩
    change alignmentOK (150+(n-150)) at H
    rwa [show 150+(n-150)=n by omega] at H
  by_cases h11 : n < 180
  · have H := align11 ⟨n-165,by omega⟩
    change alignmentOK (165+(n-165)) at H
    rwa [show 165+(n-165)=n by omega] at H
  by_cases h12 : n < 195
  · have H := align12 ⟨n-180,by omega⟩
    change alignmentOK (180+(n-180)) at H
    rwa [show 180+(n-180)=n by omega] at H
  by_cases h13 : n < 210
  · have H := align13 ⟨n-195,by omega⟩
    change alignmentOK (195+(n-195)) at H
    rwa [show 195+(n-195)=n by omega] at H
  by_cases h14 : n < 225
  · have H := align14 ⟨n-210,by omega⟩
    change alignmentOK (210+(n-210)) at H
    rwa [show 210+(n-210)=n by omega] at H
  by_cases h15 : n < 240
  · have H := align15 ⟨n-225,by omega⟩
    change alignmentOK (225+(n-225)) at H
    rwa [show 225+(n-225)=n by omega] at H
  by_cases h16 : n < 255
  · have H := align16 ⟨n-240,by omega⟩
    change alignmentOK (240+(n-240)) at H
    rwa [show 240+(n-240)=n by omega] at H
  by_cases h17 : n < 270
  · have H := align17 ⟨n-255,by omega⟩
    change alignmentOK (255+(n-255)) at H
    rwa [show 255+(n-255)=n by omega] at H
  by_cases h18 : n < 285
  · have H := align18 ⟨n-270,by omega⟩
    change alignmentOK (270+(n-270)) at H
    rwa [show 270+(n-270)=n by omega] at H
  by_cases h19 : n < 300
  · have H := align19 ⟨n-285,by omega⟩
    change alignmentOK (285+(n-285)) at H
    rwa [show 285+(n-285)=n by omega] at H
  by_cases h20 : n < 315
  · have H := align20 ⟨n-300,by omega⟩
    change alignmentOK (300+(n-300)) at H
    rwa [show 300+(n-300)=n by omega] at H
  by_cases h21 : n < 330
  · have H := align21 ⟨n-315,by omega⟩
    change alignmentOK (315+(n-315)) at H
    rwa [show 315+(n-315)=n by omega] at H
  by_cases h22 : n < 345
  · have H := align22 ⟨n-330,by omega⟩
    change alignmentOK (330+(n-330)) at H
    rwa [show 330+(n-330)=n by omega] at H
  by_cases h23 : n < 360
  · have H := align23 ⟨n-345,by omega⟩
    change alignmentOK (345+(n-345)) at H
    rwa [show 345+(n-345)=n by omega] at H
  by_cases h24 : n < 375
  · have H := align24 ⟨n-360,by omega⟩
    change alignmentOK (360+(n-360)) at H
    rwa [show 360+(n-360)=n by omega] at H
  by_cases h25 : n < 390
  · have H := align25 ⟨n-375,by omega⟩
    change alignmentOK (375+(n-375)) at H
    rwa [show 375+(n-375)=n by omega] at H
  by_cases h26 : n < 405
  · have H := align26 ⟨n-390,by omega⟩
    change alignmentOK (390+(n-390)) at H
    rwa [show 390+(n-390)=n by omega] at H
  by_cases h27 : n < 420
  · have H := align27 ⟨n-405,by omega⟩
    change alignmentOK (405+(n-405)) at H
    rwa [show 405+(n-405)=n by omega] at H
  by_cases h28 : n < 435
  · have H := align28 ⟨n-420,by omega⟩
    change alignmentOK (420+(n-420)) at H
    rwa [show 420+(n-420)=n by omega] at H
  by_cases h29 : n < 450
  · have H := align29 ⟨n-435,by omega⟩
    change alignmentOK (435+(n-435)) at H
    rwa [show 435+(n-435)=n by omega] at H
  by_cases h30 : n < 465
  · have H := align30 ⟨n-450,by omega⟩
    change alignmentOK (450+(n-450)) at H
    rwa [show 450+(n-450)=n by omega] at H
  by_cases h31 : n < 480
  · have H := align31 ⟨n-465,by omega⟩
    change alignmentOK (465+(n-465)) at H
    rwa [show 465+(n-465)=n by omega] at H
  have H := align32 ⟨n-480,by omega⟩
  change alignmentOK (480+(n-480)) at H
  rwa [show 480+(n-480)=n by omega] at H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scheduled (hT : RestrictedHead.RestrictedOvermark) (i : Fin 495) :
    BoundedSquare (CompleteCoverage.scheduled[i.val]?.getD (0,0)).1
      (CompleteCoverage.scheduled[i.val]?.getD (0,0)).2 := by
  let w := CompactScheduleBridge.saved i
  have H := CompactCarryFast.all_codes i
  change CompactCarryFast.Check w at H
  have heq : (w.a,w.m)=CompleteCoverage.scheduled[i.val]?.getD (0,0) :=
    (alignment i).1
  rw [← heq]
  change BoundedSquare w.a w.m
  by_cases he : w.a%2=0
  · exact CompactScheduleBridge.even_of_check w he H
  · have ho : w.a%2=1 := by omega
    have ha : 15 ≤ w.a := (alignment i).2 ho
    have hm : w.a ≤ w.m := H.2.1
    have hs : 0 < w.a/2 := by omega
    have hEq : 2*(w.a/2)+1=w.a := by omega
    have hv := CompactScheduleBridge.odd_valid_of_check w ho H hs
    rw [← hEq]
    exact RestrictedHead.bounded_of_valid hT (w.a/2) w.m hs (by omega)
      (by omega) (CompactCarry.rows w) hv

def LiteralInputs : Prop :=
  ∀ i : Fin 107,BoundedSquare (CompleteCoverage.literal[i.val]?.getD (0,0)).1
    (CompleteCoverage.literal[i.val]?.getD (0,0)).2

theorem finite (hT : RestrictedHead.RestrictedOvermark) (hl : LiteralInputs) :
    CompleteCoverage.FiniteInputs := by
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 495
  · simpa only [CompleteCoverage.caseAt,if_pos h0] using scheduled hT ⟨i.val,h0⟩
  · by_cases h1 : i.val < 535
    · have h := MiddleCodes.bounded ⟨i.val-495,by omega⟩
      simpa only [CompleteCoverage.caseAt,if_neg h0,if_pos h1,
        MiddleCodes.middleCode,MiddleCodes.code] using h
    · simpa only [CompleteCoverage.caseAt,if_neg h0,if_neg h1] using
        hl ⟨i.val-535,by omega⟩

/-- Exact official H2, conditional on the two remaining geometric
families only. The statement is not an unconditional solution. -/
theorem exact_of_geometry (hT : RestrictedHead.RestrictedOvermark)
    (hl : LiteralInputs) : H2AnchorEquivalence.H2Exact :=
  CompleteCoverage.exact_of_inputs (finite hT hl) (uniform hT)


end ResearchVerification.Friedland.SquareH2.ExactAssembly

end

