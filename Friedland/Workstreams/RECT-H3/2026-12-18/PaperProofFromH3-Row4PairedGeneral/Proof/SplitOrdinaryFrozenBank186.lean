import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split172
noncomputable section

variable {r b m s t d : ℕ}

/-- The labels of a single nested seat, in four bank orders.
The three owner blocks are contiguous. Successor-reserved rows are indexed
inside the successor block, never treated as external independent rows. -/
structure BankSpec where
  donorStart : ℕ
  successorStart : ℕ
  receiverStart : ℕ
  cutoff : ℕ
  units : List ℕ
  survivors : List ℕ
  outside : List ℕ
  reserved : List ℕ

/-- Finite input checks, separate from the geometric hypothesis that a row
arises from the actual tangent structure. Width and core-free size vary. -/
structure BankOK (r b m s t d : ℕ) (X : BankSpec) : Prop where
  width : (b-s)+d=m
  cutoff_lo : d≤X.cutoff
  cutoff_hi : X.cutoff≤m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=b-t
  donor_bound : X.donorStart+m≤r
  successor_bound : X.successorStart+s≤r
  receiver_bound : X.receiverStart+t≤r
  donor_successor :
    X.donorStart+m≤X.successorStart ∨ X.successorStart+s≤X.donorStart
  donor_receiver :
    X.donorStart+m≤X.receiverStart ∨ X.receiverStart+t≤X.donorStart
  successor_receiver :
    X.successorStart+s≤X.receiverStart ∨ X.receiverStart+t≤X.successorStart
  units_nd : X.units.Nodup
  survivors_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<m))=true
  survivors_ok : X.survivors.all (fun j => j<d)=true
  reserved_ok : X.reserved.all (fun j => j<s)=true
  outside_ok : X.outside.all (fun j => (j<r) &&
    ((j<X.donorStart)||(X.donorStart+m≤j)) &&
    ((j<X.successorStart)||(X.successorStart+s≤j)) &&
    ((j<X.receiverStart)||(X.receiverStart+t≤j)))=true

variable {X : BankSpec}

private theorem get_mem (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

private def embList (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

private def offset {n : ℕ} (a : ℕ) (h : a+n≤r) : Fin n ↪ Fin r where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset_val {n : ℕ} (a : ℕ) (h : a+n≤r) (j : Fin n) :
    (offset a h j).val=a+j.val := rfl

private theorem outside_bounds (h : BankOK r b m s t d X) (j : ℕ) (hj : j∈X.outside) :
    ((j<r ∧ (j<X.donorStart ∨ X.donorStart+m≤j)) ∧
      (j<X.successorStart ∨ X.successorStart+s≤j)) ∧
      (j<X.receiverStart ∨ X.receiverStart+t≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using
    List.all_eq_true.mp h.outside_ok j hj

private theorem unit_bounds (h : BankOK r b m s t d X) (j : ℕ) (hj : j∈X.units) :
    X.cutoff≤j ∧ j<m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using
    List.all_eq_true.mp h.units_ok j hj

def unitsEmb (h : BankOK r b m s t d X) : Fin X.units.length ↪ Fin m :=
  embList X.units m h.units_nd fun j hj => (unit_bounds h j hj).2

theorem units_cutoff (h : BankOK r b m s t d X) (j : Fin X.units.length) :
    X.cutoff≤(unitsEmb h j).val :=
  (unit_bounds h _ (get_mem X.units j)).1

def survivorsEmb (h : BankOK r b m s t d X) : Fin X.survivors.length ↪ Fin d :=
  embList X.survivors d h.survivors_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survivors_ok j hj

def reservedEmb (h : BankOK r b m s t d X) : Fin X.reserved.length ↪ Fin s :=
  embList X.reserved s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def outsideEmb (h : BankOK r b m s t d X) : Fin X.outside.length ↪ Fin r :=
  embList X.outside r h.outside_nd fun j hj => (outside_bounds h j hj).1.1.1

private theorem outside_mem (h : BankOK r b m s t d X) (j : Fin X.outside.length) :
    (outsideEmb h j).val∈X.outside := get_mem X.outside j

/-- The list checker entails the actual disjointness needed by the
Vandermonde construction, with no pairwise-tables or fixed dimensions. -/
def frozenLabels (h : BankOK r b m s t d X) :
    Labels r m s t X.outside.length X.reserved.length where
  donor := offset X.donorStart h.donor_bound
  successor := offset X.successorStart h.successor_bound
  receiver := offset X.receiverStart h.receiver_bound
  ordinary := outsideEmb h
  reserved := reservedEmb h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals have hd := h.donor_successor; have hr := h.donor_receiver; have hs := h.successor_receiver
    all_goals try have oi := outside_bounds h _ (outside_mem h i)
    all_goals try have oj := outside_bounds h _ (outside_mem h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (outsideEmb h).injective e
      | exfalso; omega

abbrev BankIndex (X : BankSpec) :=
  Index X.units.length X.survivors.length X.outside.length X.reserved.length

/-- In canonical bank order. Compose with the certified receipt permutation
to use a different column order. -/
def bankEquiv (h : BankOK r b m s t d X) : BankIndex X ≃ Fin (b-t) :=
  ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr h.bank_sum)

def bankMatrix (h : BankOK r b m s t d X)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (J : BankIndex X ≃ Fin (b-t)) :
    Matrix (Fin (b-t)) (Fin (b-t)) (P r b) :=
  frozenNestedMatrix (frozenLabels h) S D E (unitsEmb h) (survivorsEmb h) X.cutoff J

/-- At a local specialization, one actual frozen nested bank is full rank.
The two frames and their free-set disjointness are fixed before evaluation. -/
theorem bank_matrix_local (h : BankOK r b m s t d X)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (J : BankIndex X ≃ Fin (b-t))
    (hSD : ∀ j k, outPart S j ≠ outPart D k) :
    ∃ p : RawVar r b→ℂ, (bankMatrix h S D E J).map (eval p)=1 := by
  obtain ⟨p,hp,_,_⟩ := frozen_nested_vandermonde_local
    (frozenLabels h) S D E (unitsEmb h) (survivorsEmb h) X.cutoff J
    hSD h.width h.cutoff_lo h.cutoff_hi (units_cutoff h)
  exact ⟨p,hp⟩

/-- Exact middle readback at an arbitrary common point, not only at the
separate rank specialization. Identifying these rows with the genuine
differential rows remains a separate geometric obligation. -/
theorem bank_column_readback (h : BankOK r b m s t d X)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (J : BankIndex X ≃ Fin (b-t))
    (p : RawVar r b→ℂ) (j : Fin (b-t)) :
    let y : ListOf r b := fun h k => p (h,k)
    vecMul (fun k => eval p (nestedRow (frozenLabels h) S E
      (unitsEmb h) (survivorsEmb h) X.cutoff (J.symm j) k))
      (literalHeadQuotient (s:=t) (b:=b) D (labels y (frozenLabels h).receiver)) =
      ((bankMatrix h S D E J).map (eval p)).col j :=
  frozen_nested_column (frozenLabels h) S D E (unitsEmb h) (survivorsEmb h) X.cutoff J p j

#print axioms frozenLabels
#print axioms bank_matrix_local
#print axioms bank_column_readback
end
end RectangularH3.SmallWide.Split186
