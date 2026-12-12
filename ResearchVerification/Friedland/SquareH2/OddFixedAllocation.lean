import ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration
import ResearchVerification.Friedland.SquareH2.EvenFixedAllocation

/-! Literal fixed-floor allocation of odd-axis-complete-rank-strata,
sections 6--7. The first block has dimension three, subsequent blocks
have dimension two. The extra parity unit is carried, not a new point.
Reuse the existing pack4/pack5 arithmetic and actual group labels. -/
namespace ResearchVerification.Friedland.SquareH2.OddFixedAllocation

open SquareWidthAnchors EvenCountSchedule EvenFixedAllocation
open scoped Nat BigOperators

def dim (j : ℕ) : ℕ := if j=0 then 0 else 2*j+1
def «prefix» (s L r v j : ℕ) : ℕ :=
  if j < s then dim j*v/L else r
def raw (s L v j : ℕ) : ℕ :=
  if j < s then dim j*v%L else 0
def half (s L v j : ℕ) : ℕ :=
  if 0 < j ∧ j < s then (raw s L v j+v%2)/2 else 0
def marksAt (s L r v i : ℕ) : ℕ :=
  «prefix» s L r v (i+1)-«prefix» s L r v i

theorem dim_step (i : ℕ) : dim (i+1)=dim i+(if i=0 then 3 else 2) := by
  by_cases h : i=0
  · subst i
    decide
  · have hi : i+1≠0 := by omega
    simp only [dim,if_neg hi,if_neg h]
    omega

theorem prefix_step (s L r v i : ℕ) (hL : 0 < L)
    (ht : (2*s+1)*v ≤ L*r) :
    «prefix» s L r v i ≤ «prefix» s L r v (i+1) := by
  by_cases hi : i+1 < s
  · have hj : i < s := by omega
    simp only [«prefix»,if_pos hi,if_pos hj]
    apply Nat.div_le_div_right
    have h := dim_step i
    exact Nat.mul_le_mul_right v (by omega)
  · by_cases hj : i < s
    · simp only [«prefix»,if_pos hj,if_neg hi]
      have hd : dim i ≤ 2*s+1 := by unfold dim; split <;> omega
      have H := (Nat.mul_le_mul_right v hd).trans ht
      have hdiv := Nat.mod_add_div (dim i*v) L
      by_contra! hn
      have HH := mul_lt_mul_of_pos_left hn hL
      omega
    · simp [«prefix»,hi,hj]

theorem raw_lt (s L v i : ℕ) (hL : 0 < L) : raw s L v i < L := by
  unfold raw
  split
  · exact Nat.mod_lt _ hL
  · exact hL

theorem raw_relation (s L r v j : ℕ) (hs : 0 < s) (hj : j ≤ s)
    (ht : (2*s+1)*v ≤ L*r) :
    L*«prefix» s L r v j+raw s L v j=
      dim j*v+(if j=s then L*r-(2*s+1)*v else 0) := by
  by_cases h : j < s
  · have hne : j≠s := by omega
    simp only [«prefix»,raw,if_pos h,if_neg hne,add_zero]
    simpa only [add_comm] using Nat.mod_add_div (dim j*v) L
  · have he : j=s := by omega
    subst j
    simp only [«prefix»,raw,lt_irrefl,if_false,if_true,add_zero,dim,if_neg (Nat.ne_of_gt hs)]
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
    L*«prefix» s L r v j+2*half s L v j=
      dim j*v+(if j=0 then 0 else if j=s then L*r-(2*s+1)*v else v%2) := by
  have H := raw_relation s L r v j hs hj ht
  by_cases h0 : j=0
  · subst j
    simp [«prefix»,half,dim,hs]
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
  have hk : «prefix» s L r v i+marksAt s L r v i=«prefix» s L r v (i+1) := by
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
  change L*«prefix» s L r v i+2*half s L v i=dim i*v+δ i at h0
  change L*«prefix» s L r v (i+1)+2*half s L v (i+1)=
    dim i*v+(if i=0 then 3 else 2)*v+δ (i+1) at h1
  change L*«prefix» s L r v i+L*marksAt s L r v i=
    L*«prefix» s L r v (i+1) at H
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
  rw [sum_diffs s («prefix» s L r v) (fun i=>prefix_step s L r v i hL ht)]
  simp [«prefix»,dim,hs]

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
  have hk : «prefix» s L r v i+k=«prefix» s L r v (i+1) := by
    dsimp [k,marksAt]
    omega
  have H := congrArg (fun x : ℕ=>L*x) hk
  rw [Nat.mul_add] at H
  have hd : dim (i+1)*v=dim i*v+2*v := by
    rw [dim_step,if_neg (Nat.ne_of_gt hi),Nat.add_mul]
  rw [hd] at h1
  rw [if_neg (show i≠s by omega),add_zero] at h0
  change L*«prefix» s L r v (i+1)+c'=dim i*v+2*v+δ at h1
  change L*«prefix» s L r v i+c=dim i*v at h0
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
    simp [marksAt,«prefix»,dim,show 0 < s by omega,hs]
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

#print axioms transition
#print axioms pair_mark_bounds
#print axioms head_mark_bounds
#print axioms outgoing_eq
#print axioms bounded_of_counts

end ResearchVerification.Friedland.SquareH2.OddFixedAllocation
