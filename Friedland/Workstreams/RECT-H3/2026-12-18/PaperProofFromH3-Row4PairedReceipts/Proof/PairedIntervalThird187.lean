import PairedCyclicThird186
import SplitRoster158

namespace RectangularH3.SmallWide.Paired187
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
noncomputable section

variable {a c r k : ℕ} {M P : Fin a → ℕ} {next : Equiv.Perm (Fin a)}
variable {g : Fin a}

def outside (M P : Fin a → ℕ) (i : Fin a) (x : ℕ) : Prop :=
  x < P i ∨ P i + M i ≤ x

instance (M P : Fin a → ℕ) (i : Fin a) (x : ℕ) :
    Decidable (outside M P i x) := by unfold outside; infer_instance

/-- Finite receipt columns and a proposed seat map; all entries are read
in the original column order. Unused exterior marks need no certificate. -/
structure ThirdReceipt (c : ℕ) (M : Fin a → ℕ) (next : Equiv.Perm (Fin a))
    (g : Fin a) where
  labels : Fin (c-thirdDim M next g) → List ℕ
  rawSlot : ℕ → ℕ

def ThirdReceipt.check (D : ThirdReceipt c M next g) (P : Fin a → ℕ)
    (r k : ℕ) (i : Fin (c-thirdDim M next g)) : Prop :=
  (D.labels i).length=k ∧
    (D.labels i).all (fun x => decide (x<r ∧ outside M P g x ∧
        outside M P (next.symm g) x ∧ D.rawSlot x=i.val))=true

instance (D : ThirdReceipt c M next g) (P : Fin a → ℕ)
    (r k : ℕ) (i : Fin (c-thirdDim M next g)) :
    Decidable (D.check P r k i) := by unfold ThirdReceipt.check; infer_instance

variable (D : ThirdReceipt c M next g)
variable (hc : ∀ i, D.check P r k i)

include hc in
theorem ThirdReceipt.length_eq (i : Fin (c-thirdDim M next g)) :
    (D.labels i).length=k := (hc i).1

include hc in
theorem ThirdReceipt.label_facts (i : Fin (c-thirdDim M next g))
    (x : ℕ) (hx : x∈D.labels i) :
    x<r ∧ outside M P g x ∧ outside M P (next.symm g) x ∧
      D.rawSlot x=i.val :=
  of_decide_eq_true (List.all_eq_true.mp (hc i).2 x hx)

def ThirdReceipt.mark (i : Fin (c-thirdDim M next g)) (j : Fin k) : Fin r :=
  let h : j.val<(D.labels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (D.length_eq hc i).symm
  let x := (D.labels i)[j.val]'h
  ⟨x,(D.label_facts hc i x (List.getElem_mem h)).1⟩

theorem ThirdReceipt.mark_readback (i : Fin (c-thirdDim M next g)) (j : Fin k) :
    (D.mark hc i j).val=(D.labels i)[j.val]! := by
  let h : j.val<(D.labels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (D.length_eq hc i).symm
  exact (getElem!_pos (D.labels i) j.val h).symm

theorem ThirdReceipt.mark_facts (i : Fin (c-thirdDim M next g)) (j : Fin k) :
    outside M P g (D.mark hc i j).val ∧ outside M P (next.symm g) (D.mark hc i j).val ∧
      D.rawSlot (D.mark hc i j).val=i.val := by
  let h : j.val<(D.labels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (D.length_eq hc i).symm
  exact (D.label_facts hc i ((D.labels i)[j.val]'h) (List.getElem_mem h)).2

/-- Actual inverse-roster ownership, read back from the interval bounds
without reducing the noncomputable inverse through any finite table. -/
theorem outside_interval (R : (Σ u,Fin (M u)) ≃ Fin r)
    (form : ∀ u (j : Fin (M u)), (R ⟨u,j⟩).val=P u+j.val)
    (i : Fin a) (x : Fin r) (hx : outside M P i x.val) :
    (R.symm x).1≠i := by
  intro he
  let u := R.symm x
  change u.1=i at he
  have h1 : P u.1+u.2.val=x.val :=
    (form u.1 u.2).symm.trans (congrArg Fin.val (R.apply_symm_apply x))
  have h2 := u.2.isLt
  rw [show P u.1 = P i from congrArg P he] at h1
  have h3 : M u.1=M i := congrArg M he
  unfold outside at hx
  omega

theorem ThirdReceipt.specialize (R : (Σ u,Fin (M u)) ≃ Fin r)
    (form : ∀ u (j : Fin (M u)), (R ⟨u,j⟩).val=P u+j.val)
    (nf : ∀ u, next u ≠ u) (T : Fin (thirdDim M next g) ⊕ Fin (c-thirdDim M next g) ≃ Fin c)
    (hpos : 0 < c-thirdDim M next g) :
    ∃ q : RawVar r c → ℂ,
      (pivotBlock T ((markRows (b:=c) (thirdHead R next nf g)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (D.mark hc i j,l))
        ((polyHead T (markRows (thirdHead R next nf g))).map (eval q))=axis i := by
  let slot : Fin r → Fin (c-thirdDim M next g) :=
    fun x => ⟨D.rawSlot x.val % (c-thirdDim M next g),Nat.mod_lt _ hpos⟩
  apply specialize_receipt_third (c:=c) R next nf g T slot id (D.mark hc)
  · intro i j
    have h := D.mark_facts hc i j
    exact ⟨outside_interval R form g _ h.1, outside_interval R form (next.symm g) _ h.2.1⟩
  · intro i j
    apply Fin.ext
    change D.rawSlot (D.mark hc i j).val % (c-thirdDim M next g)=i.val
    rw [(D.mark_facts hc i j).2.2,Nat.mod_eq_of_lt i.isLt]

#print axioms ThirdReceipt.mark_readback
#print axioms ThirdReceipt.specialize
end
end RectangularH3.SmallWide.Paired187
