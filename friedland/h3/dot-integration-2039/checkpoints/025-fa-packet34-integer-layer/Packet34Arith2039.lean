import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-!
Integer certificate interface for the original V24 Lemma 7.34 main/last packet.
The geometric conclusion is intentionally NOT asserted here.  A separate
physical packet theorem must consume the actual weights and points.
-/
namespace FAHall2039
set_option Elab.async false

def weight (d p q j : ℕ) : ℕ :=
  if j < d then (p-q)+d+1-2*(j+1)
  else d+q+1-2*(j-d+1)

def allWeight (d p q : ℕ) : ℕ :=
  if p=0 then 0 else ((List.range (d+q)).map fun j => weight d p q j).sum

def chosenWeight (d p q mask : ℕ) : ℕ :=
  if p=0 then 0 else
    ((List.range (d+q)).map fun j =>
      if mask.testBit j then weight d p q j else 0).sum

def wholeOK (d ell : ℕ) (A : List ℕ) : Prop :=
  A.all (fun x => decide (d+1≤x ∧ x≤ell)) = true

instance (d ell : ℕ) (A : List ℕ) : Decidable (wholeOK d ell A) := by
  unfold wholeOK
  infer_instance

/-- Lists A/B are ordinary packet lengths, p=0 means no special packet.
For p>0, p-q and q are main/last lengths and the mask chooses B's weights.
The total-weight and selected-weight bounds are retained as literal checked
facts, not silently inferred for an ill-formed packet. -/
def Packet34PlanOK
    (d M ellA ellB y : ℕ) (A B : List ℕ) (p q mask : ℕ) : Prop :=
  0<d ∧ wholeOK d ellA A ∧ wholeOK d ellB B ∧
  (p=0 ∧ q=0 ∧ mask=0 ∨
    d+2≤p ∧ d+1≤p-q ∧ q≤d ∧ p≤ellA ∧ p≤ellB ∧ mask<2^(d+q)) ∧
  A.sum+B.sum+p=M ∧ allWeight d p q=d*p ∧
  chosenWeight d p q mask≤allWeight d p q ∧
  d*B.sum+chosenWeight d p q mask=y

instance (d M ellA ellB y : ℕ) (A B : List ℕ) (p q mask : ℕ) :
    Decidable (Packet34PlanOK d M ellA ellB y A B p q mask) := by
  unfold Packet34PlanOK
  infer_instance

def payA (d : ℕ) (A : List ℕ) (p q mask : ℕ) : ℕ :=
  d*A.sum+(allWeight d p q-chosenWeight d p q mask)
def payB (d : ℕ) (B : List ℕ) (p q mask : ℕ) : ℕ :=
  d*B.sum+chosenWeight d p q mask

theorem wholeOK_mem {d ell : ℕ} {A : List ℕ} (ok : wholeOK d ell A)
    {x : ℕ} (mem : x ∈ A) : d+1≤x ∧ x≤ell := by
  unfold wholeOK at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok x mem)

/-- The two actual payment totals equal exactly the original d*M arms. -/
theorem packet34_payments
    {d M ellA ellB y : ℕ} {A B : List ℕ} {p q mask : ℕ}
    (ok : Packet34PlanOK d M ellA ellB y A B p q mask) :
    payA d A p q mask + payB d B p q mask = d*M ∧
    payB d B p q mask = y := by
  obtain ⟨_,_,_,_,hm,ht,hb,hy⟩ := ok
  refine ⟨?_,hy⟩
  unfold payA payB
  have sums : allWeight d p q-chosenWeight d p q mask+chosenWeight d p q mask =
      allWeight d p q := Nat.sub_add_cancel hb
  have mulsum : d*A.sum+d*B.sum+d*p=d*M := by
    rw [←Nat.mul_add,←Nat.mul_add,hm]
  omega

#print axioms wholeOK_mem
#print axioms packet34_payments
end FAHall2039
