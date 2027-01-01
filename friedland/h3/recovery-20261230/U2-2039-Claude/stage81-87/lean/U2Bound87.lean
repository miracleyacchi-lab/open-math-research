import U2Columns86
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77
theorem Achieved.union {r s:ℕ} (ha:Achieved P d Q e x m r) (hb:Achieved P d Q e x m s) :
    Achieved P d Q e x m (max r s):=by
  rcases le_total r s with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

theorem Achieved.sup {ι:Type} (s:Finset ι) (f:ι→ℕ)
    (nil:Achieved P d Q e x m 0) (h:∀i∈s,Achieved P d Q e x m (f i)):
    Achieved P d Q e x m (s.sup f):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact nil
  | @insert i t _ ih=>
    rw [Finset.sup_insert]
    exact (h i (by simp)).union (ih (fun j hj=>h _ (Finset.mem_insert_of_mem hj)))

def rows87 (P d Q e x m:ℕ) :=
  (Finset.range (x+1)).sup (fun v=>Abound v m P (d+1)+Abound (x-v) m Q (e+1))
def cols87 (P d Q e x m:ℕ) :=
  (Finset.range (m+1)).sup (fun v=>Abound x v P (d+1)+Abound x (m-v) Q (e+1))
def common87 (P d Q e x m:ℕ) :=
  (Finset.range x).sup (fun v=>merged84 P d Q e v (x-1-v) m)

def J87 (P d Q e x m:ℕ) :=
  max (max (rows87 P d Q e x m) (cols87 P d Q e x m))
    (max (common87 P d Q e x m)
      (if m≤P ∧ m≤Q ∧ P*(d+1)≤(P-3)*m ∧ Q*(e+1)≤(Q-3)*m
       then min (x*m) (P*(d+1)+Q*(e+1)) else 0))

theorem realizeJ87 (hp:d+1≤P) (hq:e+1≤Q) (x m:ℕ):
    Achieved P d Q e x m (J87 P d Q e x m):=by
  have nil:Achieved P d Q e x m 0:=(split hp hq x 0 m).lower (Nat.zero_le _)
  refine Achieved.union (Achieved.union ?_ ?_) (Achieved.union ?_ ?_)
  · refine Achieved.sup _ _ nil ?_
    intro i hi
    have hi':i≤x:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have t:=split hp hq i (x-i) m
    rw [Nat.add_sub_of_le hi'] at t
    exact t
  · refine Achieved.sup _ _ nil ?_
    intro i hi
    have hi':i≤m:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have t:=cols86 hp hq x i (m-i)
    rw [Nat.add_sub_of_le hi'] at t
    exact t
  · refine Achieved.sup _ _ nil ?_
    intro i hi
    have hi':i<x:=Finset.mem_range.mp hi
    have t:=merged hp hq i (x-1-i) m
    rw [show i+(x-1-i)+1=x by omega] at t
    exact t
  split
  · rename_i h
    exact eq82_85 hp hq h.1 h.2.1 h.2.2.1 h.2.2.2 x
  exact nil

theorem Uniform.bound87 {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:Uniform a b)
    (hp:d+1≤P) (hq:e+1≤Q) (hx:x≤K) (hm:m≤l):
    J87 P d Q e x m≤dimension (a.cut hx hm) (b.cut hx hm):=
  h.2.2 hx hm (realizeJ87 hp hq x m)

theorem joint87 (hp:d+1≤P) (hq:e+1≤Q) (K l:ℕ):
    ∃(a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ),
    a.Proper ∧ b.Proper ∧
    ∀ (x m:ℕ) (hx:x≤K) (hm:m≤l) (c:Fin P→ℂ) (c':Fin Q→ℂ),
    J87 P d Q e x m ≤ finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  obtain ⟨a,b,h⟩:=simultaneous (show d≤P by omega) (show e≤Q by omega) K l
  refine ⟨a,b,h.1,h.2.1,fun _ _ hx hm c c'=>?_⟩
  rw [←dimension_eq]
  exact h.bound87 hp hq hx hm

#print axioms realizeJ87
#print axioms joint87
end Pack77
end
end RectangularH3.U2Jan
