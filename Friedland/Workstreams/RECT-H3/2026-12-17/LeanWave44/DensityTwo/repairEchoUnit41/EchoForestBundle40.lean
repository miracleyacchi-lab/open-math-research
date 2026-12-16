import EchoForestRaster39

/-! Verify the whole matrix product by a carry-free packed row sum.
This is a reduction *to* the original inverse guard; no assumption of
small floating-point errors, random sampling, or native evaluation. -/
namespace RectangularH3.Wide29.Forest39.Raster.Bundle

def digit (b x k : Nat) := (x / b^k) % b
def table (b : Nat) (A : Nat → Nat) (i k : Nat) := digit b (A i) k
def total (A V : Nat → Nat) (n : Nat) := tally (fun i => V i*A i) n
def part (b : Nat) (A V : Nat → Nat) (n t : Nat) :=
  tally (fun i => V i*(A i / b^t)) n
def limb (b : Nat) (A V : Nat → Nat) (n t : Nat) :=
  tally (fun i => V i*digit b (A i) t) n

theorem segment (b : Nat) (A V : Nat → Nat) (n t : Nat) :
    part b A V n t = limb b A V n t + b*part b A V n (t+1) := by
  induction n with
  | zero => simp [part,limb,tally]
  | succ n ih =>
    change part b A V n t + V n*(A n / b^t) =
      (limb b A V n t + V n*digit b (A n) t) +
        b*(part b A V n (t+1) + V n*(A n/b^(t+1)))
    have h : A n / b^t=digit b (A n) t+b*(A n/b^(t+1)) := by
      rw [digit,Nat.pow_succ,←Nat.div_div_eq_div_mul,Nat.mod_add_div]
    rw [ih,h,Nat.mul_add (V n),Nat.mul_left_comm (V n) b,
      Nat.add_add_add_comm,Nat.mul_add b]

theorem bounded {b a v : Nat} {A V : Nat → Nat} {n t : Nat}
    (ha : ∀ i, i<n → digit b (A i) t≤a) (hv : ∀ i, i<n → V i≤v) :
    limb b A V n t≤n*(v*a) := by
  induction n with
  | zero => simp [limb,tally]
  | succ n ih =>
    change limb b A V n t+V n*digit b (A n) t≤_
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i h => ha i (Nat.lt_succ_of_lt h))
      (fun i h => hv i (Nat.lt_succ_of_lt h)))
      (Nat.mul_le_mul (hv n (Nat.lt_succ_self _)) (ha n (Nat.lt_succ_self _)))

theorem quotient {b n : Nat} {A V : Nat → Nat} {t : Nat}
    (lt : ∀ i, i<t → limb b A V n i<b) :
    total A V n / b^t=part b A V n t := by
  induction t with
  | zero => simp [total,part]
  | succ t ih =>
    have r := lt t (Nat.lt_succ_self _)
    rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,ih (fun i h => lt i (Nat.lt_succ_of_lt h)),
      segment,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt r),Nat.div_eq_of_lt r,Nat.zero_add]

theorem extract {b n a v : Nat} {A V : Nat → Nat}
    (hb : n*(v*a)<b)
    (ha : ∀ i, i<n → ∀ t, t<n → digit b (A i) t≤a)
    (hv : ∀ i, i<n → V i≤v) (t : Nat) (ht : t<n) :
    digit b (total A V n) t=limb b A V n t := by
  have h (i : Nat) (hi : i<n) : limb b A V n i<b :=
    Nat.lt_of_le_of_lt (bounded (fun u d => ha u d i hi) hv) hb
  rw [digit,quotient (fun i hi => h i (Nat.lt_trans hi ht)),segment,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h t ht)]

theorem all_true {f : Nat → Prop} [DecidablePred f] (n : Nat)
    (h : ∀ i, i<n → f i) : run n f=true := by
  unfold run
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,Bool.and_eq_true]
    exact ⟨ih (fun i a => h i (Nat.lt_succ_of_lt a)),decide_eq_true (h n (Nat.lt_succ_self _))⟩

abbrev cap (n b a v : Nat) (A : Nat → Nat) (V : Nat → Nat → Nat) :=
  n*(v*a)<b ∧
  (run n fun i => run n fun u => table b A i u≤a) ∧
  (run n fun i => run n fun u => V i u≤v)

def product (p n b : Nat) (A : Nat → Nat) (V : Nat → Nat → Nat) (i : Nat) :=
  let s := total A (V i) n
  run n fun u => digit b s u % p = if i=u then 1 else 0

theorem checked {p n b a v : Nat} {A : Nat → Nat} {V : Nat → Nat → Nat}
    (cap₀ : cap n b a v A V) (ok : run n (fun i => product p n b A V i)=true) :
    run n (fun i => inverse p n (table b A) V i)=true := by
  apply all_true
  intro i hi
  unfold inverse
  apply all_true
  intro u hu
  have h : digit b (total A (V i) n) u % p = if i=u then 1 else 0 :=
    read (read ok ⟨i,hi⟩) ⟨u,hu⟩
  have ha (l : Nat) (h : l<n) (t : Nat) (d : t<n) : digit b (A l) t≤a :=
    read (read cap₀.2.1 ⟨l,h⟩) ⟨t,d⟩
  have hv (l : Nat) (h : l<n) : V i l≤v := read (read cap₀.2.2 ⟨i,hi⟩) ⟨l,h⟩
  rw [extract cap₀.1 ha hv u hu] at h
  exact h

#print axioms checked
end RectangularH3.Wide29.Forest39.Raster.Bundle

