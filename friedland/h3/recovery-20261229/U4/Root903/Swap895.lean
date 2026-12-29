import Check317
namespace Swap895
open Check317
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 130000

def W (_c s i : Nat) := s / 2^(32*i) % 65536
def back (_c s i : Nat) := s / 2^(32*i+16) % 65536
def apart (c s i : Nat) :=
  let u:=W c s i
  let v:=W c s (prev c i)
  let j:=(i+1)%c
  u≠i ∧ v≠i ∧ u≠v ∧ j≠i ∧ j≠u ∧ j≠v
instance (c s i : Nat) : Decidable (apart c s i) := by unfold apart;dsimp only;infer_instance
def clear (c s h j : Nat) := j≠h ∧ j≠W c s (prev c h) ∧ j≠(h+1)%c
instance (c s h j : Nat) : Decidable (clear c s h j) := by unfold clear;infer_instance
def valid (s a b c r z i : Nat) : Prop :=
  let h:=mate z i
  let j:=prev c i
  let u:=W c s i
  let v:=W c s j
  let k:=K z i
  let l:=K z u
  let x:=amount z i
  h<c ∧ mate z h=i ∧ (mark z i=1 → mark z h=0) ∧
  u<c ∧ back c s i<c ∧ back c s u=i ∧ W c s (back c s i)=i ∧ apart c s i ∧
  (mark z h=1 → clear c s h i ∧ clear c s h u ∧ clear c s h v) ∧
  net z i+r=c*k+net z ((i+1)%c) ∧
  5≤k ∧ k+l+K z v+3≤b ∧ 2*k≤a ∧ 2*x≤l*(l-1) ∧
  (mark z i=1 ∨ mark z ((i+1)%c)=1 → 1≤x ∧ x≠2 ∧ 2*x+2≠l*(l-1)) ∧
  (a-k)*(b-k)+mark z i≤r-k+(l*(l-1)-2*x)+2*amount z j+mark z h

instance (s a b c r z i : Nat) : Decidable (valid s a b c r z i) := by
  unfold valid;dsimp only;infer_instance
def check (s a b c r z : Nat) : Bool := decide (5≤c ∧ a≤b) &&
  Levels289.walk (fun i => decide (valid s a b c r z i)) c
theorem read {s a b c r z : Nat} (h : check s a b c r z=true) :
    (5≤c ∧ a≤b) ∧ ∀ i, i<c → valid s a b c r z i := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun i hi=>of_decide_eq_true (Levels289.sound h.2 hi)⟩
#print axioms read
end Swap895
