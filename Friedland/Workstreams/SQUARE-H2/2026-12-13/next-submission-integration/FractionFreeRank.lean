import Mathlib

/-! Fraction-free rank replay: repeatedly drop an eliminated column.
Each certificate consists only of pivot row indices. No inverse
matrix, floating point calculation, or externally asserted rank.
Source candidate; the smoke proof below checks actual projected
radial rows of the (23,23,23) literal-anchor template. -/
namespace ResearchVerification.Friedland.SquareH2.FractionFreeRank

open scoped BigOperators
abbrev F := ZMod 1009
abbrev Row (n : ℕ) := Vector ℤ n

set_option maxRecDepth 100000 in
theorem prime1009 : Nat.Prime 1009 := by decide +kernel

def evalRow {n : ℕ} (r : Row n) (v : Fin n → F) : F :=
  ∑ j : Fin n, (r[j.val] : F)*v j

def annihilates {n : ℕ} (rs : List (Row n)) (v : Fin n → F) : Prop :=
  ∀ r ∈ rs, evalRow r v=0

def pick {A : Type} : List A → ℕ → Option A
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => pick xs i

theorem pick_mem {A : Type} (xs : List A) (i : ℕ) (x : A)
    (h : pick xs i=some x) : x∈xs := by
  induction xs generalizing i with
  | nil => simp [pick] at h
  | cons y ys ih =>
    cases i with
    | zero =>
      have he : y=x := Option.some.inj h
      exact List.mem_cons.mpr (Or.inl he.symm)
    | succ i =>
      exact List.mem_cons.mpr (Or.inr (ih i h))

/-- The first coefficient is eliminated; if it is already zero
modulo 1009, keep the remaining coefficients unchanged. -/
def clearTail {n : ℕ} (p r : Row (n+1)) : Row n :=
  Vector.ofFn fun j : Fin n =>
    if r[0]%1009=0 then r[j.val+1]
    else (p[0]*r[j.val+1]-r[0]*p[j.val+1])%1009

theorem clearTail_entry {n : ℕ} (p r : Row (n+1)) (j : Fin n) :
    (clearTail p r)[j.val] =
      if r[0]%1009=0 then r[j.val+1]
      else (p[0]*r[j.val+1]-r[0]*p[j.val+1])%1009 := by
  simp [clearTail]

theorem eval_split {n : ℕ} (r : Row (n+1)) (v : Fin (n+1) → F) :
    evalRow r v = (r[0] : F)*v 0+
      ∑ j : Fin n,(r[j.val+1] : F)*v j.succ := by
  unfold evalRow
  rw [Fin.sum_univ_succ]
  rfl

theorem clearTail_sound {n : ℕ} (p r : Row (n+1)) (v : Fin (n+1) → F)
    (hp : evalRow p v=0) (hr : evalRow r v=0) :
    evalRow (clearTail p r) (fun j => v j.succ)=0 := by
  rw [eval_split] at hp hr
  have hcast (z : ℤ) : ((z % 1009 : ℤ) : F) = (z : F) :=
    ZMod.intCast_mod z 1009
  by_cases h : r[0]%1009=0
  · have hc : ((r[0] : ℤ) : F)=0 := by
      calc
        _ = ((r[0] % 1009 : ℤ) : F) := (hcast _).symm
        _ = 0 := by exact_mod_cast h
    rw [hc,zero_mul,zero_add] at hr
    unfold evalRow
    simp only [clearTail_entry,if_pos h]
    exact hr
  · unfold evalRow
    simp only [clearTail_entry,if_neg h,hcast,Int.cast_sub,Int.cast_mul]
    calc
      _ = (p[0] : F)*(∑ j : Fin n,(r[j.val+1] : F)*v j.succ) -
        (r[0] : F)*(∑ j : Fin n,(p[j.val+1] : F)*v j.succ) := by
          simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = 0 := by
        have h1 : (∑ j : Fin n,(p[j.val+1] : F)*v j.succ)= -((p[0] : F)*v 0) :=
          eq_neg_of_add_eq_zero_right hp
        have h2 : (∑ j : Fin n,(r[j.val+1] : F)*v j.succ)= -((r[0] : F)*v 0) :=
          eq_neg_of_add_eq_zero_right hr
        rw [h1,h2]
        ring

/-- Finite computation, with no matrix inversion or proof data in
the rows. The recursion strictly decreases the column count. -/
def check : (n : ℕ) → List (Row n) → List ℕ → Bool
  | 0,_,_ => true
  | _+1,_,[] => false
  | n+1,rs,i::is =>
    match pick rs i with
    | none => false
    | some p => decide ((p[0] : F)≠0) &&
      check n (rs.map (clearTail p)) is

theorem check_zero (n : ℕ) (rs : List (Row n)) (tr : List ℕ)
    (h : check n rs tr=true) (v : Fin n → F) (hv : annihilates rs v) :
    v=0 := by
  let : Fact (Nat.Prime 1009) := ⟨prime1009⟩
  induction n generalizing tr with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    cases tr with
    | nil => simp [check] at h
    | cons i is =>
      cases hp : pick rs i with
      | none => simp [check,hp] at h
      | some p =>
        have h' : (decide ((p[0] : F)≠0) &&
            check n (rs.map (clearTail p)) is)=true := by
          simpa only [check,hp] using h
        obtain ⟨hp0,ht⟩ := Bool.and_eq_true_iff.mp h'
        have hpv := hv p (pick_mem rs i p hp)
        have hz : (fun j : Fin n => v j.succ)=0 := by
          apply ih (rs.map (clearTail p)) is ht
          intro r hr
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
          exact clearTail_sound p q v hpv (hv q hq)
        have hz' (j : Fin n) : v j.succ=0 := congrFun hz j
        have h0 : v 0=0 := by
          rw [eval_split] at hpv
          simp only [hz',mul_zero,Finset.sum_const_zero,add_zero] at hpv
          exact (mul_eq_zero.mp hpv).resolve_left (of_decide_eq_true hp0)
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact h0
        · exact hz' j

/-- Actual matrix application can be read as a row-list kernel test. -/
theorem matrix_kernel {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ)
    (tr : List ℕ)
    (hc : check n (List.ofFn (fun i : Fin r => Vector.ofFn (A i))) tr=true)
    (v : Fin n → F) (hv : (A.map (Int.castRingHom F)).mulVec v=0) : v=0 := by
  apply check_zero n _ tr hc v
  intro row hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simpa [evalRow,Matrix.mulVec,dotProduct,Matrix.map_apply] using congrFun hv i

section ActualSample

/-- Frozen actual original seed from literal-anchor-window-unification
for (a,m,h,k)=(23,23,9,21). Only the long pure factors are needed here.
The data below are generated from that seed, not arbitrary minors. -/
def lcgNext (s : ℕ) : ℕ := (1664525*s+1013904223)%4294967296
def drawAux : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,s =>
    let t := lcgNext s
    (t/256)%1009 :: drawAux n t
def sample : Array ℕ := (drawAux (378+23*45) 20492064).toArray
def longY (t j : ℕ) : ℤ := sample[378+t*45+23+j]?.getD 0
def longZ (t j : ℕ) : ℤ := sample[378+t*45+34+j]?.getD 0
def priv (f : ℕ → ℕ → ℤ) (p : ℕ) : ℕ :=
  if f p 0%1009=0 then 1 else 0
def proj (f : ℕ → ℕ → ℤ) (p t j : ℕ) : ℤ :=
  let l := priv f p
  let u := if j=0 then 1-l else j+1
  (f p l*f t u-f t l*f p u)%1009
def other (p t : ℕ) : ℕ := if t<p then t else t+1
def border (p : Fin 23) : Matrix (Fin 22) (Fin 19) ℤ :=
  fun t j =>
    let v := other p.val t.val
    if j.val<10 then
      (proj longY p.val v 0*proj longZ p.val v j.val)%1009
    else (proj longY p.val v (j.val-9)*proj longZ p.val v 0)%1009

def trace (p : Fin 23) : List ℕ :=
  (![
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  ] : Fin 23 → List ℕ) p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_private :
    ∀ p : Fin 23, longY p.val (priv longY p.val)%1009≠0 ∧
      longZ p.val (priv longZ p.val)%1009≠0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_0 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (0:Fin 23) t)))
    (trace (0:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_1 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (1:Fin 23) t)))
    (trace (1:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_2 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (2:Fin 23) t)))
    (trace (2:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_3 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (3:Fin 23) t)))
    (trace (3:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_4 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (4:Fin 23) t)))
    (trace (4:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_5 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (5:Fin 23) t)))
    (trace (5:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_6 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (6:Fin 23) t)))
    (trace (6:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_7 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (7:Fin 23) t)))
    (trace (7:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_8 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (8:Fin 23) t)))
    (trace (8:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_9 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (9:Fin 23) t)))
    (trace (9:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_10 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (10:Fin 23) t)))
    (trace (10:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_11 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (11:Fin 23) t)))
    (trace (11:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_12 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (12:Fin 23) t)))
    (trace (12:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_13 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (13:Fin 23) t)))
    (trace (13:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_14 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (14:Fin 23) t)))
    (trace (14:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_15 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (15:Fin 23) t)))
    (trace (15:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_16 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (16:Fin 23) t)))
    (trace (16:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_17 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (17:Fin 23) t)))
    (trace (17:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_18 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (18:Fin 23) t)))
    (trace (18:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_19 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (19:Fin 23) t)))
    (trace (19:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_20 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (20:Fin 23) t)))
    (trace (20:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_21 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (21:Fin 23) t)))
    (trace (21:Fin 23))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_22 : check 19
    (List.ofFn (fun t : Fin 22 => Vector.ofFn (border (22:Fin 23) t)))
    (trace (22:Fin 23))=true := by
  decide +kernel

theorem sample_rank (p : Fin 23) (v : Fin 19 → F)
    (hv : ((border p).map (Int.castRingHom F)).mulVec v=0) : v=0 := by
  apply matrix_kernel (border p) (trace p) _ v hv
  fin_cases p
  · exact sample_0
  · exact sample_1
  · exact sample_2
  · exact sample_3
  · exact sample_4
  · exact sample_5
  · exact sample_6
  · exact sample_7
  · exact sample_8
  · exact sample_9
  · exact sample_10
  · exact sample_11
  · exact sample_12
  · exact sample_13
  · exact sample_14
  · exact sample_15
  · exact sample_16
  · exact sample_17
  · exact sample_18
  · exact sample_19
  · exact sample_20
  · exact sample_21
  · exact sample_22

end ActualSample

#print axioms check_zero
#print axioms matrix_kernel
#print axioms sample_private
#print axioms sample_rank
end ResearchVerification.Friedland.SquareH2.FractionFreeRank
