import ResearchVerification.Friedland.SquareH2.EvenCountSchedule
import ResearchVerification.Friedland.SquareGroupedArithmetic

/-! The fixed-floor allocation in cases A and B of even-grouped-closure.
Use q=m-1 and half-carries. The terminal excess is the actual ceiling
slack, not an additional point. This file contains only arithmetic and
the actual finite group-count realization. -/

namespace ResearchVerification.Friedland.SquareH2.EvenFixedAllocation

open SquareWidthAnchors EvenCountSchedule
open scoped Nat BigOperators

def «prefix» (s q r v i : ℕ) : ℕ := if i < s then i*v/q else r
def halfCarry (s q v i : ℕ) : ℕ := if i < s then i*v%q else 0
def marksAt (s q r v i : ℕ) : ℕ :=
  «prefix» s q r v (i+1)-«prefix» s q r v i

theorem carry_lt (s q v i : ℕ) (hq : 0 < q) :
    halfCarry s q v i < q := by
  unfold halfCarry
  split
  · exact Nat.mod_lt _ hq
  · exact hq

theorem prefix_step (s q r v i : ℕ) (hq : 0 < q) (ht : s*v ≤ q*r) :
    «prefix» s q r v i ≤ «prefix» s q r v (i+1) := by
  by_cases hi : i+1 < s
  · have hj : i < s := by omega
    simp only [«prefix»,if_pos hi,if_pos hj]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right v (Nat.le_succ i))
  · by_cases hj : i < s
    · simp only [«prefix»,if_neg hi,if_pos hj]
      have h₁ := Nat.mod_add_div (i*v) q
      have h₂ := Nat.mul_le_mul_right v (show i ≤ s by omega)
      by_contra! H
      have hh := mul_lt_mul_of_pos_left H hq
      omega
    · simp [«prefix»,hi,hj]

theorem prefix_relation (s q r v j : ℕ) (hj : j ≤ s)
    (ht : s*v ≤ q*r) :
    q*«prefix» s q r v j+halfCarry s q v j=
      j*v+(if j=s then q*r-s*v else 0) := by
  by_cases h : j < s
  · have hne : j≠s := by omega
    simp only [«prefix»,halfCarry,if_pos h,if_neg hne,add_zero]
    simpa only [add_comm] using Nat.mod_add_div (j*v) q
  · have he : j=s := by omega
    subst j
    simp only [«prefix»,halfCarry,lt_irrefl,if_false,if_true,add_zero]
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
  have hK : «prefix» s q r v i+marksAt s q r v i=«prefix» s q r v (i+1) := by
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
  rw [sum_diffs s («prefix» s q r v) (fun i => prefix_step s q r v i hq ht)]
  simp [«prefix»,hs]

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

#print axioms rank_data
#print axioms mark_bounds
#print axioms pack4_ok
#print axioms pack5_ok
#print axioms outgoing_eq

end ResearchVerification.Friedland.SquareH2.EvenFixedAllocation
