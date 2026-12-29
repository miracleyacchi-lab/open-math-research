import Levels289
namespace Route906
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 136000
def word (z i : Nat) := z / 2^(64*i) % 2^64
def box (y i : Nat) := y / 2^(96*i) % 2^96
def H (z i : Nat) := word z i % 256
def mark (z i : Nat) := word z i / 256 % 2
def mate (z i : Nat) := word z i / 512 % 256
def net (z i : Nat) := word z i / 131072 % 32768
def x0 (z i : Nat) := word z i / 2^32 % 256
def x1 (z i : Nat) := word z i / 2^40 % 256
def x2 (z i : Nat) := word z i / 2^48 % 256
def x3 (z i : Nat) := word z i / 2^56 % 256
def atJ (w j:Nat) := w / 2^(8*j) % 256
def hit (z q i:Nat) := i=x0 z q ∨ i=x1 z q ∨ i=x2 z q ∨ i=x3 z q
instance (z q i:Nat) : Decidable (hit z q i) := by unfold hit;infer_instance
def units (w q n:Nat) := Nat.rec (motive:=fun _=>Nat) 0
  (fun j h=>h+if atJ w j=q then 2*j else 0) n
def give (z y q d:Nat) := units (box y d) q (H z d)
def far (c z h i:Nat) := i≠h ∧ i≠x0 z h ∧ i≠(h+1)%c
instance (c z h i:Nat) : Decidable (far c z h i) := by unfold far;infer_instance
def valid (a b c r z y i:Nat) : Prop :=
  let j:=(i+1)%c
  let h:=mate z i
  let A:=x0 z i
  let B:=x1 z i
  let C:=x2 z i
  let D:=x3 z i
  let k:=H z i
  h<c ∧ mate z h=i ∧ (mark z i=1 → mark z h=0) ∧
  A<c ∧ B<c ∧ C<c ∧ D<c ∧ A≠B ∧ A≠C ∧ A≠D ∧ B≠C ∧ B≠D ∧ C≠D ∧
  ¬hit z i i ∧ ¬hit z i j ∧ j≠i ∧
  (mark z h=1 → far c z h i ∧ far c z h A ∧ far c z h B ∧ far c z h C ∧ far c z h D) ∧
  (mark z i=1 → atJ (box y A) 1=i) ∧
  net z i+r=c*k+net z j ∧ 5≤k ∧ 2*k≤a ∧ k+(H z A+(H z B+(H z C+H z D)))+3≤b ∧
  (a-k)*(b-k)+mark z i≤r-k+(give z y i A+(give z y i B+(give z y i C+give z y i D)))+mark z h
instance (a b c r z y i:Nat) : Decidable (valid a b c r z y i) := by
  unfold valid;dsimp only;infer_instance

def sources (c z w i:Nat) := Levels289.walk (fun j=>
  let q:=atJ w j
  decide (q<c ∧ hit z q i)) (H z i)
def check (a b c r z y : Nat) : Bool :=
  decide (5≤c ∧ a≤b) && Levels289.walk
    (fun i=>decide (valid a b c r z y i) && sources c z (box y i) i) c
theorem read {a b c r z y:Nat} (h:check a b c r z y=true) :
    (5≤c ∧ a≤b) ∧ ∀ i,i<c → valid a b c r z y i ∧
      ∀ j,j<H z i → atJ (box y i) j<c ∧ hit z (atJ (box y i) j) i := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1,?_⟩
  intro i hi
  have t:=Levels289.sound h.2 hi
  rw [Bool.and_eq_true] at t
  exact ⟨of_decide_eq_true t.1,fun j hj=>of_decide_eq_true (Levels289.sound t.2 hj)⟩
#print axioms read
end Route906
