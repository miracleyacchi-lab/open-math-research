import PairedBankRaw187

/-! Executable canonical bank indices. Checks compare the forward permutation,
not the possibly noncomputable inverse of a chart or equivalence. -/
namespace RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split172

variable {r b m s t d : ℕ} {X : BankSpec}

def bankCanonicalIndex : BankIndex X → ℕ
  | .inl (.inl i) => i.val
  | .inl (.inr i) => X.units.length+i.val
  | .inr (.inl i) => (X.units.length+X.survivors.length)+i.val
  | .inr (.inr i) => (X.units.length+X.survivors.length)+(X.outside.length+i.val)

def bankCanonicalTag : BankIndex X → Option ℕ
  | .inl (.inl i) => some (X.donorStart+X.units[i.val]!)
  | .inl (.inr _) => none
  | .inr (.inl i) => some X.outside[i.val]!
  | .inr (.inr i) => some (X.successorStart+X.reserved[i.val]!)

noncomputable def bankReceiptOrder (h : BankOK r b m s t d X) (p : List ℕ)
    (hp : p.length=b-t) (hn : p.Nodup) (hb : p.all (fun j => j<b-t)=true) :
    BankIndex X ≃ Fin (b-t) :=
  (bankEquiv h).trans (receiptOrderEquiv p hp hn hb)

theorem bankEquiv_val (h : BankOK r b m s t d X) (u : BankIndex X) :
    (bankEquiv h u).val=bankCanonicalIndex u := by
  rcases u with (u|u)|(u|u) <;> rfl

theorem bankReceiptOrder_val (h : BankOK r b m s t d X) (p : List ℕ)
    (hp : p.length=b-t) (hn : p.Nodup) (hb : p.all (fun j => j<b-t)=true) (u : BankIndex X) :
    (bankReceiptOrder h p hp hn hb u).val=p[bankCanonicalIndex u]! := by
  change (receiptOrderEquiv p hp hn hb (bankEquiv h u)).val=_
  rw [receiptOrder_val]
  have he := bankEquiv_val h u
  rw [← he]
  exact (getElem!_pos p (bankEquiv h u).val (by rw [hp]; exact (bankEquiv h u).isLt)).symm

theorem bankCanonicalTag_eq (h : BankOK r b m s t d X) (u : BankIndex X) :
    bankCanonicalTag u=(bankRawLabel h u).map Fin.val := by
  rcases u with (u|u)|(u|u)
  · change some (X.donorStart+X.units[u.val]!)=some (X.donorStart+X.units[u.val])
    rw [getElem!_pos X.units u.val u.isLt]
  · rfl
  · change some X.outside[u.val]! = some X.outside[u.val]
    rw [getElem!_pos X.outside u.val u.isLt]
  · change some (X.successorStart+X.reserved[u.val]!)=some (X.successorStart+X.reserved[u.val])
    rw [getElem!_pos X.reserved u.val u.isLt]

theorem bankRawLabel_bind (h : BankOK r b m s t d X) (p : List ℕ)
    (hp : p.length=b-t) (hn : p.Nodup) (hb : p.all (fun j => j<b-t)=true)
    (tags : Fin (b-t) → Option (Fin r)) (raw : ℕ → Option ℕ)
    (link : ∀ j, (tags j).map Fin.val=raw j.val)
    (check : ∀ u : BankIndex X, raw p[bankCanonicalIndex u]! = bankCanonicalTag u)
    (j : Fin (b-t)) :
    tags j = bankRawLabel h ((bankReceiptOrder h p hp hn hb).symm j) := by
  let u := (bankReceiptOrder h p hp hn hb).symm j
  have hj : (bankReceiptOrder h p hp hn hb) u=j := Equiv.apply_symm_apply _ _
  have hval := bankReceiptOrder_val h p hp hn hb u
  rw [hj] at hval
  have he : (tags j).map Fin.val=(bankRawLabel h u).map Fin.val := by
    rw [link,hval,check,bankCanonicalTag_eq h u]
  cases ht : tags j <;> cases hr : bankRawLabel h u <;> simp only [ht,hr,Option.map_none,
    Option.map_some,reduceCtorEq,Option.some.injEq] at he ⊢
  exact Fin.ext he

#print axioms bankRawLabel_bind
end RectangularH3.SmallWide.Split186
