import ThirdPointwiseMaskChecker102
import ThirdGapCheckedGates101

namespace RectangularH3.ThirdGap.Pointwise
open scoped Nat

def ClassFacts (a j : Nat) (S Q : List Nat) : Prop :=
  let n := S.length
  let cost := 2*j+1
  let s := S.foldl max 0
  let q := Q.foldl max 0
  (4 ≤ n ∧ n ≤ a ∧ S.sum = Q.sum ∧
    cost*(a+n-1)+(s+2*q) ≤ Q.sum ∧
    cost*(a+n-1)+(2*s+q) ≤ Q.sum) ∧
  (∀ m ∈ S, ((a-1)/n+2)*cost ≤ m) ∧
  (∀ x ∈ Q, 2*cost ≤ x)

def ClassRows (u : Cert) (j : Nat) : List Row :=
  (rows u).filter (fun r => r.d == j)

def senders (u : Cert) (j : Nat) : List Nat := (ClassRows u j).map Row.m

def total (u : Cert) : Nat := (senders u 1).sum+2*(senders u 2).sum

def slack (u : Cert) : Nat := total u-((rows u).map Row.X).sum

def targetRows (u : Cert) : List (Row × Nat × Nat) := (rows u).map (fun r =>
  let Z := r.X + (r.i+1)*slack u/u.a-r.i*slack u/u.a
  let q₂ := Z*(senders u 2).sum/total u + r.bit
  (r,Z,q₂))

def targets (u : Cert) (j : Nat) : List Nat :=
  (targetRows u).map (fun v => if j=1 then v.2.1-2*v.2.2 else v.2.2)

def PointwiseFacts (u : Cert) : Prop :=
  (9 ≤ u.a ∧ u.a ≤ u.b ∧
    c u < (u.a-1)*(u.b-1) ∧ c u ≤ R u ∧ u.mask < 2^u.a ∧
    R u=((rows u).map Row.m).sum ∧ 0 < total u ∧ ((rows u).map Row.X).sum ≤ total u ∧
    R u*L u = c u*(u.a*u.b-R u)+slack u) ∧
  (∀ r ∈ rows u, 0 < r.m ∧ 0 < r.K ∧ 5 ≤ r.e ∧
    (r.d=1 ∨ r.d=2) ∧ u.b ≤ M u r.i+M u (next u r.i) ∧ R u ≤ r.Xplus) ∧
  (∀ v ∈ targetRows u, let r := v.1; let Z := v.2.1; let q₂ := v.2.2
    let q₁ := Z-2*q₂
    2*q₂ ≤ Z ∧ r.X ≤ q₁+2*q₂ ∧ 2*ceil q₁ r.e+3*ceil q₂ r.e ≤ r.K) ∧
  ClassFacts u.a 1 (senders u 1) (targets u 1) ∧
  ClassFacts u.a 2 (senders u 2) (targets u 2)

theorem check_sound {u : Cert} (h : check u = true) : PointwiseFacts u := by
  simpa only [check,PointwiseFacts,rawBounds,ClassFacts,checkClass,senders,ClassRows,targets,
    targetRows,total,slack,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc,if_true,if_neg (by decide : (2:Nat) ≠ 1)] using h

theorem checked_row {u : Cert} (h : PointwiseFacts u) {i : Nat} (hi : i < u.a) :
    0 < M u i ∧ 0 < K u i ∧ 5 ≤ e u i ∧ (D u i=1 ∨ D u i=2) ∧
      u.b ≤ M u i+M u (next u i) ∧ R u ≤ Xplus u i := by
  let v : Row := ⟨i,M u i,D u i,K u i,e u i,Xplus u i,X u i,bit u i⟩
  have hv : v ∈ rows u := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  exact h.2.1 v hv

/-- The arithmetic certificate uses exactly the paper's literal critical
rank on the checked ordered dimensions, not a replacement rank. -/
theorem check_critical_eq {u : Cert} (h : PointwiseFacts u) :
    R u = EarlyTransport46.thirdLiteralExpected101 u.a u.b (c u) := by
  have ha : 9 ≤ u.a := h.1.1
  have hb : u.a ≤ u.b := h.1.2.1
  have hd : L u+c u = u.a+u.b+c u-2 := by unfold L; omega
  unfold R ceil EarlyTransport46.thirdLiteralExpected101
  rw [hd]
  symm
  exact Nat.ceilDiv_eq_add_pred_div _ _

#print axioms check_sound
#print axioms checked_row
#print axioms check_critical_eq
end RectangularH3.ThirdGap.Pointwise
