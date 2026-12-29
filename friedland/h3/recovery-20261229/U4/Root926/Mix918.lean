import Route906
namespace Mix918
open Route906
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 170000

def frame (a b c r s v p:Nat) : Prop :=
  let l:=a+b-2
  let y:=a*b-r-s*l
  let u:=y+s*(s-1)
  4≤s ∧ 2≤v ∧ 2*v≤c ∧ 3*s+1≤a ∧ a≤b ∧ c*s+v=r ∧
  r+(s*l+y)=a*b ∧ y+s*(s+1)<l ∧ a+b+2*s+u+3≤r ∧
  2*u≤l+2*p ∧ 2*p≤u+3 ∧ 2*p≤(a-2*s)*((b-2*s-1)/s)
instance (a b c r s v p:Nat) : Decidable (frame a b c r s v p) := by
  unfold frame;dsimp only;infer_instance
def fresh (c s v d j q:Nat) : Prop :=
  q<c ∧ (j<s → q<v ∨ 2*v≤q) ∧ (s≤j → q<v) ∧ (j<s → q<v → d≠q+v)
instance (c s v d j q:Nat) : Decidable (fresh c s v d j q) := by unfold fresh;infer_instance
def step (c s v z w i:Nat) := Levels289.walk (fun j=>
  let q:=atJ w j
  decide (fresh c s v i j q ∧ hit z q i)) (H z i)
def fixed (z y s i:Nat) := units (box y (x0 z i)) i s+(units (box y (x1 z i)) i s+
    (units (box y (x2 z i)) i s+units (box y (x3 z i)) i s))
def valid (a b c r s v p z y i:Nat) : Prop :=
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
  net z i+r=c*k+net z j ∧ 5≤k ∧ 2*k≤a ∧
  (2*v≤i → k+(H z A+(H z B+(H z C+H z D)))+3≤b) ∧
  (2*v≤i → (a-k)*(b-k)+mark z i≤r-k+(give z y i A+(give z y i B+(give z y i C+give z y i D)))+mark z h) ∧
  k=(if v≤i ∧ i<2*v then s+1 else s) ∧ (2*v≤i → 2*v≤h) ∧
  (mark z i=1 → 2*v≤i) ∧ (i<v → fixed z y s i=2*p)
instance (a b c r s v p z y i:Nat) : Decidable (valid a b c r s v p z y i) := by
  unfold valid;dsimp only;infer_instance
def check (a b c r s v p z y:Nat) : Bool :=
  decide (frame a b c r s v p) && Levels289.walk
    (fun i=>decide (valid a b c r s v p z y i) && step c s v z (box y i) i) c
theorem read {a b c r s v p z y:Nat} (h:check a b c r s v p z y=true) :
    frame a b c r s v p ∧ ∀ i,i<c → valid a b c r s v p z y i ∧
      ∀ j,j<H z i → fresh c s v i j (atJ (box y i) j) ∧ hit z (atJ (box y i) j) i := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1,?_⟩
  intro i hi
  have t:=Levels289.sound h.2 hi
  rw [Bool.and_eq_true] at t
  exact ⟨of_decide_eq_true t.1,fun j hj=>of_decide_eq_true (Levels289.sound t.2 hj)⟩
#print axioms read
end Mix918
