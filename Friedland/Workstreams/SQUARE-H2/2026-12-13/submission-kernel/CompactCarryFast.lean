import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompactCarry
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionClosedSchurCore

/-! Low-overhead Boolean audit of exactly the same arithmetic gates.
All actual group multiplicities are reconstructed; no native_decide,
external rank oracle or geometric certificate is imported here.
The separate adapter transports these gates to Even/OddCountSchedule. -/
namespace ResearchVerification.Friedland.SquareH2.CompactCarryFast

open scoped Nat BigOperators
open CompactCarry (Code codes rows)
open ClosedSchurCore (fourAt)

abbrev Counts (s : ℕ) := Fin s → Fin 6 → ℕ
abbrev Large := {j : Fin 6 // 2 ≤ j.val+1}

def entry (rs : Array (Array ℕ)) (i j : ℕ) : ℕ :=
  (rs[i]?.getD #[])[j]?.getD 0

def counts (s : ℕ) (rs : Array (Array ℕ)) : Counts s :=
  fun i j => entry rs i.val j.val

def expectedCount (a m : ℕ) : ℕ := a*m*m ⌈/⌉ (a+m+m-2)

def marks {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*C i j

def incoming {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*j.val*C i j

def nextSize {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*C ⟨i.val+1,h⟩ j.val
  else 0

def nextCarry {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*j.val.val*C ⟨i.val+1,h⟩ j.val
  else 0

def inBound {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  ∀ j : Fin 6,0 < C i j → j.val+1 ≤ G

def outBound {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  if h : i.val+1 < s then
    ∀ j : Large,0 < C ⟨i.val+1,h⟩ j.val → j.val.val+1 ≤ G
  else True

instance {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) :
    Decidable (inBound C i G) := by unfold inBound; infer_instance

instance {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) :
    Decidable (outBound C i G) := by
  unfold outBound
  split <;> infer_instance

def endpointTest (k u G H E : ℕ) : Prop :=
  if G=1 then fourAt k u G H 0 ≤ 4*(E:ℤ)+3
  else max (fourAt k u G H (max 0 ((H:ℤ)-2*u)))
    (fourAt k u G H (min (k:ℤ) H)) ≤ 4*(E:ℤ)+3

instance (k u G H E : ℕ) : Decidable (endpointTest k u G H E) := by
  unfold endpointTest
  infer_instance

/-- Exactly the old even/odd pair gate except for its final alternative:
the two-endpoint test implies the old four-rank exactCost gate.
The explicit Gin positivity is used by that implication. -/
def pairGate {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (Gin Gout H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expectedCount a m
  let u := m-k
  let E := r-B-k
  k ≤ m ∧ B ≤ m ∧ inBound C i Gin ∧ outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+incoming C i ≤ k*(2*m-2)+nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ (1≤Gin ∧ endpointTest k u Gin H E))

instance {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (Gin Gout H : ℕ) : Decidable (pairGate C a m i Gin Gout H) := by
  unfold pairGate
  infer_instance

def tripleRank (m r0 H : ℕ) : Prop :=
  0 < H ∧ H < m ∧ 3*m+2 ≤ r0 ∧
    (H*(2*m-H) ≤ r0 ∨
      max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1)) ≤ 2*(r0-m) ∨
      (4*m-4 ≤ r0 ∧
        max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1)) ≤ 3*(r0-m)))

instance (m r0 H : ℕ) : Decidable (tripleRank m r0 H) := by
  unfold tripleRank
  infer_instance

def headGate {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (G H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expectedCount a m
  m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
    inBound C i 1 ∧ outBound C i G ∧
    3*(m*m-r) ≤ k*(2*m-2)+nextCarry C i ∧
    (B=0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H))

instance {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (G H : ℕ) : Decidable (headGate C a m i G H) := by
  unfold headGate
  infer_instance

def Check (w : Code) : Prop :=
  let s := w.a/2
  let rs := rows w
  let C := counts s rs
  8≤w.a ∧ w.a≤w.m ∧ (∑ i : Fin s,marks C i)=expectedCount w.a w.m ∧
    ∀ i : Fin s,
      let Gin := entry rs i.val 6
      let Gout := entry rs i.val 7
      let H := entry rs i.val 8
      if w.a%2=1 ∧ i.val=0 then headGate C w.a w.m i Gout H
      else pairGate C w.a w.m i Gin Gout H

instance (w : Code) : Decidable (Check w) := by
  unfold Check
  infer_instance

def checkAt (i : ℕ) : Prop := Check (codes[i]?.getD ⟨0,0,0,0,0,0⟩)
instance (i : ℕ) : Decidable (checkAt i) := by unfold checkAt; infer_instance


/-- Fixed six-term arithmetic, avoiding dependent enumeration of Fin 6
and the proof-carrying subtype of nonsingleton groups. -/
def sum6 (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem sum6_eq (f : Fin 6 → ℕ) :
    (∑ j : Fin 6, f j) =
      f 0+f 1+f 2+f 3+f 4+f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem sumLarge_eq (f : Fin 6 → ℕ) :
    (∑ j : Large,f j.val)=f 1+f 2+f 3+f 4+f 5 := by
  classical
  have H := Fintype.sum_subtype_add_sum_subtype
    (fun j : Fin 6 => 2 ≤ j.val+1) f
  have hz : (∑ j : {j : Fin 6 // ¬ 2 ≤ j.val+1}, f j.val)=f 0 := by
    let e : {j : Fin 6 // ¬ 2 ≤ j.val+1} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by decide⟩
        left_inv := by
          intro j
          apply Subtype.ext
          apply Fin.ext
          have hp := j.property
          change (0 : ℕ)=j.val.val
          change ¬ 2 ≤ j.val.val+1 at hp
          omega
        right_inv := by intro j; cases j; rfl }
    rw [← e.symm.sum_comp]
    simp [e]
  rw [hz,sum6_eq] at H
  change (∑ j : Large,f j.val)+f 0 = f 0+f 1+f 2+f 3+f 4+f 5 at H
  omega

def ownN (rs : Array (Array ℕ)) (i : ℕ) : ℕ :=
  sum6 (fun j => (j+1)*entry rs i j)

def inN (rs : Array (Array ℕ)) (i : ℕ) : ℕ :=
  sum6 (fun j => (j+1)*j*entry rs i j)

def outN (rs : Array (Array ℕ)) (s i : ℕ) : ℕ :=
  if i+1<s then
    2*entry rs (i+1) 1 + 3*entry rs (i+1) 2 +
    4*entry rs (i+1) 3 + 5*entry rs (i+1) 4 + 6*entry rs (i+1) 5
  else 0

def outCarryN (rs : Array (Array ℕ)) (s i : ℕ) : ℕ :=
  if i+1<s then
    2*entry rs (i+1) 1 + 6*entry rs (i+1) 2 +
    12*entry rs (i+1) 3 + 20*entry rs (i+1) 4 + 30*entry rs (i+1) 5
  else 0

theorem own_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    marks (counts s rs) i = ownN rs i.val := by
  rw [marks,sum6_eq]
  rfl

theorem incoming_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    incoming (counts s rs) i = inN rs i.val := by
  rw [incoming,sum6_eq]
  rfl

theorem out_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    nextSize (counts s rs) i = outN rs s i.val := by
  unfold nextSize outN
  split <;> rename_i h
  · exact sumLarge_eq (fun j : Fin 6 =>
      (j.val+1)*counts s rs ⟨i.val+1,h⟩ j)
  · rfl

theorem outCarry_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    nextCarry (counts s rs) i = outCarryN rs s i.val := by
  unfold nextCarry outCarryN
  split <;> rename_i h
  · exact sumLarge_eq (fun j : Fin 6 =>
      (j.val+1)*j.val*counts s rs ⟨i.val+1,h⟩ j)
  · rfl

/-- A Boolean implication on each group size. Its truth is
transferred to the original universally quantified group bound. -/
def inB (rs : Array (Array ℕ)) (i G : ℕ) : Bool :=
  (List.range 6).all (fun j => decide (entry rs i j=0 ∨ j+1≤G))

def outB (rs : Array (Array ℕ)) (s i G : ℕ) : Bool :=
  if i+1<s then
    (List.range 5).all (fun j => decide (entry rs (i+1) (j+1)=0 ∨ j+2≤G))
  else true

theorem inB_sound (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) (G : ℕ)
    (h : inB rs i.val G=true) : inBound (counts s rs) i G := by
  intro j hj
  have H := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  have D := of_decide_eq_true H
  change entry rs i.val j.val=0 ∨ j.val+1≤G at D
  rcases D with h0|hg
  · change 0<entry rs i.val j.val at hj
    omega
  · exact hg

theorem outB_sound (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) (G : ℕ)
    (h : outB rs s i.val G=true) : outBound (counts s rs) i G := by
  unfold outBound
  split <;> rename_i hi
  · intro j hj
    have hv := j.val.isLt
    have hp := j.property
    have H : j.val.val-1<5 := by omega
    have hB := h
    unfold outB at hB
    rw [if_pos hi] at hB
    have D := of_decide_eq_true
      (List.all_eq_true.mp hB (j.val.val-1) (List.mem_range.mpr H))
    have he : j.val.val-1+1=j.val.val := by omega
    rw [he] at D
    change 0<entry rs (i.val+1) j.val.val at hj
    rcases D with h0|hg
    · omega
    · omega
  · trivial

def pairB (rs : Array (Array ℕ)) (a m s i Gin Gout H : ℕ) : Bool :=
  let k := ownN rs i
  let B := outN rs s i
  let r := expectedCount a m
  let u := m-k
  let E := r-B-k
  inB rs i Gin && (outB rs s i Gout &&
    decide (k ≤ m ∧ B ≤ m ∧
      (u+Gin)^2-Gin ≤ E ∧
      2*(m*m-r)+inN rs i ≤ k*(2*m-2)+outCarryN rs s i ∧
      0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
      (H*(2*m-H) ≤ r-B ∨ (1 ≤ Gin ∧ endpointTest k u Gin H E))))

def headB (rs : Array (Array ℕ)) (a m s i G H : ℕ) : Bool :=
  let k := ownN rs i
  let B := outN rs s i
  let r := expectedCount a m
  inB rs i 1 && (outB rs s i G &&
    decide (m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
      3*(m*m-r) ≤ k*(2*m-2)+outCarryN rs s i ∧
      (B = 0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H))))

theorem pairB_sound (s a m : ℕ) (rs : Array (Array ℕ)) (i : Fin s)
    (Gin Gout H : ℕ) (h : pairB rs a m s i.val Gin Gout H=true) :
    pairGate (counts s rs) a m i Gin Gout H := by
  let k := ownN rs i.val
  let B := outN rs s i.val
  let r := expectedCount a m
  let u := m-k
  let E := r-B-k
  change (inB rs i.val Gin && (outB rs s i.val Gout &&
    decide (k ≤ m ∧ B ≤ m ∧
      (u+Gin)^2-Gin ≤ E ∧
      2*(m*m-r)+inN rs i.val ≤ k*(2*m-2)+outCarryN rs s i.val ∧
      0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
      (H*(2*m-H) ≤ r-B ∨ (1 ≤ Gin ∧ endpointTest k u Gin H E)))))=true at h
  obtain ⟨hi,hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ho,hnum⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hk,hB,hc,ht,hpos,hHm,hneed,hg⟩ := of_decide_eq_true hnum
  unfold pairGate
  rw [own_eq,out_eq,incoming_eq,outCarry_eq]
  exact ⟨hk,hB,inB_sound s rs i Gin hi,outB_sound s rs i Gout ho,
    hc,ht,hpos,hHm,hneed,hg⟩

theorem headB_sound (s a m : ℕ) (rs : Array (Array ℕ)) (i : Fin s)
    (G H : ℕ) (h : headB rs a m s i.val G H=true) :
    headGate (counts s rs) a m i G H := by
  let k := ownN rs i.val
  let B := outN rs s i.val
  let r := expectedCount a m
  change (inB rs i.val 1 && (outB rs s i.val G &&
    decide (m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
      3*(m*m-r) ≤ k*(2*m-2)+outCarryN rs s i.val ∧
      (B = 0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H)))))=true at h
  obtain ⟨hi,hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ho,hnum⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hk,hmax,hfit,hB,hc,hg⟩ := of_decide_eq_true hnum
  unfold headGate
  rw [own_eq,out_eq,outCarry_eq]
  exact ⟨hk,hmax,hfit,hB,inB_sound s rs i 1 hi,outB_sound s rs i G ho,hc,hg⟩

def totalN (rs : Array (Array ℕ)) (s : ℕ) : ℕ :=
  ((List.range s).map (ownN rs)).sum

theorem total_eq (rs : Array (Array ℕ)) (s : ℕ) :
    (∑ i : Fin s, marks (counts s rs) i)=totalN rs s := by
  simp only [own_eq,totalN]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc,List.range_succ,List.map_append,List.sum_append]
    simp only [Fin.val_castSucc,Fin.val_last,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero]
    rw [ih]

def rowB (w : Code) (rs : Array (Array ℕ)) (i : ℕ) : Bool :=
  let s := w.a/2
  let Gin := entry rs i 6
  let Gout := entry rs i 7
  let H := entry rs i 8
  if w.a%2=1 ∧ i=0 then headB rs w.a w.m s i Gout H
  else pairB rs w.a w.m s i Gin Gout H

def fastCheck (w : Code) : Bool :=
  let rs := rows w
  let s := w.a/2
  decide (8 ≤ w.a ∧ w.a ≤ w.m ∧ totalN rs s = expectedCount w.a w.m) &&
    (List.range s).all (rowB w rs)

theorem fast_sound (w : Code) (h : fastCheck w=true) : Check w := by
  let rs := rows w
  let s := w.a/2
  change (decide (8 ≤ w.a ∧ w.a ≤ w.m ∧ totalN rs s = expectedCount w.a w.m) &&
    (List.range s).all (rowB w rs))=true at h
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hm,hr⟩ := of_decide_eq_true hn
  refine ⟨ha,hm,?_,?_⟩
  · rw [total_eq]
    exact hr
  · intro i
    have H := List.all_eq_true.mp hs i.val (List.mem_range.mpr i.isLt)
    by_cases hi : w.a%2=1 ∧ i.val=0
    · simp only [rowB,if_pos hi] at H
      dsimp only
      rw [if_pos hi]
      exact headB_sound _ _ _ _ i _ _ H
    · simp only [rowB,if_neg hi] at H
      dsimp only
      rw [if_neg hi]
      exact pairB_sound _ _ _ _ i _ _ _ H

def fastAt (i : ℕ) : Bool := fastCheck (codes[i]?.getD ⟨0,0,0,0,0,0⟩)

/- Boolean computation produces only one equality proof per batch. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_0 :
    ((List.range 15).all (fun j => fastAt (0+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_1 :
    ((List.range 15).all (fun j => fastAt (15+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_2 :
    ((List.range 15).all (fun j => fastAt (30+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_3 :
    ((List.range 15).all (fun j => fastAt (45+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_4 :
    ((List.range 15).all (fun j => fastAt (60+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_5 :
    ((List.range 15).all (fun j => fastAt (75+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_6 :
    ((List.range 15).all (fun j => fastAt (90+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_7 :
    ((List.range 15).all (fun j => fastAt (105+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_8 :
    ((List.range 15).all (fun j => fastAt (120+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_9 :
    ((List.range 15).all (fun j => fastAt (135+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_10 :
    ((List.range 15).all (fun j => fastAt (150+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_11 :
    ((List.range 15).all (fun j => fastAt (165+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_12 :
    ((List.range 15).all (fun j => fastAt (180+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_13 :
    ((List.range 15).all (fun j => fastAt (195+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_14 :
    ((List.range 15).all (fun j => fastAt (210+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_15 :
    ((List.range 15).all (fun j => fastAt (225+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_16 :
    ((List.range 15).all (fun j => fastAt (240+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_17 :
    ((List.range 15).all (fun j => fastAt (255+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_18 :
    ((List.range 15).all (fun j => fastAt (270+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_19 :
    ((List.range 15).all (fun j => fastAt (285+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_20 :
    ((List.range 15).all (fun j => fastAt (300+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_21 :
    ((List.range 15).all (fun j => fastAt (315+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_22 :
    ((List.range 15).all (fun j => fastAt (330+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_23 :
    ((List.range 15).all (fun j => fastAt (345+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_24 :
    ((List.range 15).all (fun j => fastAt (360+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_25 :
    ((List.range 15).all (fun j => fastAt (375+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_26 :
    ((List.range 15).all (fun j => fastAt (390+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_27 :
    ((List.range 15).all (fun j => fastAt (405+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_28 :
    ((List.range 15).all (fun j => fastAt (420+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_29 :
    ((List.range 15).all (fun j => fastAt (435+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_30 :
    ((List.range 15).all (fun j => fastAt (450+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_31 :
    ((List.range 15).all (fun j => fastAt (465+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_32 :
    ((List.range 15).all (fun j => fastAt (480+j)))=true := by
  decide +kernel

theorem all_fast (i : Fin 495) : fastAt i.val=true := by
  let n := i.val
  have hn : n<495 := i.isLt
  change fastAt n=true
  by_cases h0 : n<15
  · have H := List.all_eq_true.mp fast_batch_0 (n-0)
        (List.mem_range.mpr (by omega))
    rwa [show 0+(n-0)=n by omega] at H
  by_cases h1 : n<30
  · have H := List.all_eq_true.mp fast_batch_1 (n-15)
        (List.mem_range.mpr (by omega))
    rwa [show 15+(n-15)=n by omega] at H
  by_cases h2 : n<45
  · have H := List.all_eq_true.mp fast_batch_2 (n-30)
        (List.mem_range.mpr (by omega))
    rwa [show 30+(n-30)=n by omega] at H
  by_cases h3 : n<60
  · have H := List.all_eq_true.mp fast_batch_3 (n-45)
        (List.mem_range.mpr (by omega))
    rwa [show 45+(n-45)=n by omega] at H
  by_cases h4 : n<75
  · have H := List.all_eq_true.mp fast_batch_4 (n-60)
        (List.mem_range.mpr (by omega))
    rwa [show 60+(n-60)=n by omega] at H
  by_cases h5 : n<90
  · have H := List.all_eq_true.mp fast_batch_5 (n-75)
        (List.mem_range.mpr (by omega))
    rwa [show 75+(n-75)=n by omega] at H
  by_cases h6 : n<105
  · have H := List.all_eq_true.mp fast_batch_6 (n-90)
        (List.mem_range.mpr (by omega))
    rwa [show 90+(n-90)=n by omega] at H
  by_cases h7 : n<120
  · have H := List.all_eq_true.mp fast_batch_7 (n-105)
        (List.mem_range.mpr (by omega))
    rwa [show 105+(n-105)=n by omega] at H
  by_cases h8 : n<135
  · have H := List.all_eq_true.mp fast_batch_8 (n-120)
        (List.mem_range.mpr (by omega))
    rwa [show 120+(n-120)=n by omega] at H
  by_cases h9 : n<150
  · have H := List.all_eq_true.mp fast_batch_9 (n-135)
        (List.mem_range.mpr (by omega))
    rwa [show 135+(n-135)=n by omega] at H
  by_cases h10 : n<165
  · have H := List.all_eq_true.mp fast_batch_10 (n-150)
        (List.mem_range.mpr (by omega))
    rwa [show 150+(n-150)=n by omega] at H
  by_cases h11 : n<180
  · have H := List.all_eq_true.mp fast_batch_11 (n-165)
        (List.mem_range.mpr (by omega))
    rwa [show 165+(n-165)=n by omega] at H
  by_cases h12 : n<195
  · have H := List.all_eq_true.mp fast_batch_12 (n-180)
        (List.mem_range.mpr (by omega))
    rwa [show 180+(n-180)=n by omega] at H
  by_cases h13 : n<210
  · have H := List.all_eq_true.mp fast_batch_13 (n-195)
        (List.mem_range.mpr (by omega))
    rwa [show 195+(n-195)=n by omega] at H
  by_cases h14 : n<225
  · have H := List.all_eq_true.mp fast_batch_14 (n-210)
        (List.mem_range.mpr (by omega))
    rwa [show 210+(n-210)=n by omega] at H
  by_cases h15 : n<240
  · have H := List.all_eq_true.mp fast_batch_15 (n-225)
        (List.mem_range.mpr (by omega))
    rwa [show 225+(n-225)=n by omega] at H
  by_cases h16 : n<255
  · have H := List.all_eq_true.mp fast_batch_16 (n-240)
        (List.mem_range.mpr (by omega))
    rwa [show 240+(n-240)=n by omega] at H
  by_cases h17 : n<270
  · have H := List.all_eq_true.mp fast_batch_17 (n-255)
        (List.mem_range.mpr (by omega))
    rwa [show 255+(n-255)=n by omega] at H
  by_cases h18 : n<285
  · have H := List.all_eq_true.mp fast_batch_18 (n-270)
        (List.mem_range.mpr (by omega))
    rwa [show 270+(n-270)=n by omega] at H
  by_cases h19 : n<300
  · have H := List.all_eq_true.mp fast_batch_19 (n-285)
        (List.mem_range.mpr (by omega))
    rwa [show 285+(n-285)=n by omega] at H
  by_cases h20 : n<315
  · have H := List.all_eq_true.mp fast_batch_20 (n-300)
        (List.mem_range.mpr (by omega))
    rwa [show 300+(n-300)=n by omega] at H
  by_cases h21 : n<330
  · have H := List.all_eq_true.mp fast_batch_21 (n-315)
        (List.mem_range.mpr (by omega))
    rwa [show 315+(n-315)=n by omega] at H
  by_cases h22 : n<345
  · have H := List.all_eq_true.mp fast_batch_22 (n-330)
        (List.mem_range.mpr (by omega))
    rwa [show 330+(n-330)=n by omega] at H
  by_cases h23 : n<360
  · have H := List.all_eq_true.mp fast_batch_23 (n-345)
        (List.mem_range.mpr (by omega))
    rwa [show 345+(n-345)=n by omega] at H
  by_cases h24 : n<375
  · have H := List.all_eq_true.mp fast_batch_24 (n-360)
        (List.mem_range.mpr (by omega))
    rwa [show 360+(n-360)=n by omega] at H
  by_cases h25 : n<390
  · have H := List.all_eq_true.mp fast_batch_25 (n-375)
        (List.mem_range.mpr (by omega))
    rwa [show 375+(n-375)=n by omega] at H
  by_cases h26 : n<405
  · have H := List.all_eq_true.mp fast_batch_26 (n-390)
        (List.mem_range.mpr (by omega))
    rwa [show 390+(n-390)=n by omega] at H
  by_cases h27 : n<420
  · have H := List.all_eq_true.mp fast_batch_27 (n-405)
        (List.mem_range.mpr (by omega))
    rwa [show 405+(n-405)=n by omega] at H
  by_cases h28 : n<435
  · have H := List.all_eq_true.mp fast_batch_28 (n-420)
        (List.mem_range.mpr (by omega))
    rwa [show 420+(n-420)=n by omega] at H
  by_cases h29 : n<450
  · have H := List.all_eq_true.mp fast_batch_29 (n-435)
        (List.mem_range.mpr (by omega))
    rwa [show 435+(n-435)=n by omega] at H
  by_cases h30 : n<465
  · have H := List.all_eq_true.mp fast_batch_30 (n-450)
        (List.mem_range.mpr (by omega))
    rwa [show 450+(n-450)=n by omega] at H
  by_cases h31 : n<480
  · have H := List.all_eq_true.mp fast_batch_31 (n-465)
        (List.mem_range.mpr (by omega))
    rwa [show 465+(n-465)=n by omega] at H
  have H := List.all_eq_true.mp fast_batch_32 (n-480)
    (List.mem_range.mpr (by omega))
  rwa [show 480+(n-480)=n by omega] at H

theorem all_codes (i : Fin 495) : checkAt i.val := fast_sound _ (all_fast i)

#print axioms fast_sound
#print axioms all_codes

end ResearchVerification.Friedland.SquareH2.CompactCarryFast
