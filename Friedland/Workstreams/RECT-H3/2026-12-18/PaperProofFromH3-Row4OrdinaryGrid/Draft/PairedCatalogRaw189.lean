import PairedUnitRecognition186
import PairedSeatCertificate186

/-! Draft: checked arithmetic rules for ordinary, leading, terminal and
tail raw tags. The owner lookup is a candidate, not a trusted roster inverse:
the numeric range check establishes the corresponding physical mark. -/
namespace RectangularH3.SmallWide.Paired186
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ} {next : Equiv.Perm (Fin a)}

structure CatalogRawBands (b : ℕ) (M : Fin a → ℕ) (next : Equiv.Perm (Fin a))
    (W T : Fin a → ℕ) where
  start : Fin a → ℕ
  paint : Fin a → ℕ → ℕ
  candidate : ℕ → Fin a
  leading : Fin a → CoreBand b M next W T
  terminal : Fin a → Option (CoreBand b M next W T)
  tail : Fin a → TailBand b M next W T
  tailBound : ∀ o, T (tail o).owner ≤ (tail o).d

variable (C : CatalogRawBands b M next W T)

def CatalogRawBands.coreRule (g : Fin a) (q : CoreBand b M next W T) (m e : ℕ) : Prop :=
  (C.start q.owner+q.base ≤ m ∧ m < C.start q.owner+q.base+(q.widthPred+1)) ∧
  (C.start q.owner+q.base ≤ e ∧ e < C.start q.owner+q.base+(q.widthPred+1)) ∧
  m ≠ e ∧
  (if m<e then m-(C.start q.owner+q.base) else m-(C.start q.owner+q.base)-1) < q.d ∧
  C.paint q.owner (min m e-C.start q.owner) = g.val

instance (g : Fin a) (q : CoreBand b M next W T) (m e : ℕ) :
    Decidable (C.coreRule g q m e) := by
  unfold CatalogRawBands.coreRule
  infer_instance

def CatalogRawBands.tailRule (g : Fin a) (q : TailBand b M next W T) (m e : ℕ) : Prop :=
  C.start q.owner+W q.owner ≤ m ∧ m < e ∧ e < C.start q.owner+W q.owner+T q.owner ∧
  C.paint q.owner (m-C.start q.owner) = g.val

instance (g : Fin a) (q : TailBand b M next W T) (m e : ℕ) :
    Decidable (C.tailRule g q m e) := by
  unfold CatalogRawBands.tailRule
  infer_instance

def CatalogRawBands.terminalRule (g : Fin a) (o : Fin a) (m e : ℕ) : Prop :=
  match C.terminal o with
  | none => False
  | some q => C.coreRule g q m e

instance (g o : Fin a) (m e : ℕ) : Decidable (C.terminalRule g o m e) := by
  unfold CatalogRawBands.terminalRule
  split <;> infer_instance

def CatalogRawBands.rule (g : Fin a) (m e : ℕ) : Prop :=
  m = e ∨ C.coreRule g (C.leading (C.candidate e)) m e ∨
    C.terminalRule g (C.candidate e) m e ∨ C.tailRule g (C.tail (C.candidate e)) m e

instance (g : Fin a) (m e : ℕ) : Decidable (C.rule g m e) := by
  unfold CatalogRawBands.rule
  infer_instance

variable (R : (Σ i, Fin (M i)) ≃ Fin r) (P : ∀ i, Fin (M i) → Fin a)
  (hLabel : ∀ i (l : Fin (M i)), (lab R i l).val = C.start i+l.val)
  (hPaint : ∀ i (l : Fin (M i)), (P i l).val = C.paint i l.val)

include hLabel hPaint in
theorem CatalogRawBands.recognize (g : Fin a) {m e : Fin r} (h : C.rule g m.val e.val) :
    UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g m e := by
  have core : ∀ q : CoreBand b M next W T, C.coreRule g q m.val e.val →
      UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g m e := by
    intro q hq
    rcases hq with ⟨hm,he,hne,hsel,hink⟩
    apply unit_recognize_core R P C.start hLabel g q m e hm he hne hsel
    intro l hl
    apply Fin.ext
    rwa [hPaint,hl]
  rcases h with h | h | h | h
  · have he : m=e := Fin.ext h
    rw [he]
    exact .ordinary g e
  · exact core _ h
  · unfold CatalogRawBands.terminalRule at h
    split at h
    · exact False.elim h
    · exact core _ h
  · rcases h with ⟨hm,hlt,he,hink⟩
    apply unit_recognize_tail R P C.start hLabel g (C.tail (C.candidate e.val)) m e hm hlt he
      (C.tailBound (C.candidate e.val))
    intro l hl
    apply Fin.ext
    rwa [hPaint,hl]

def CatalogRawBands.checkCell (g : Fin a) (r : ℕ) (p : Option ℕ × ℕ) : Bool :=
  match p.1 with
  | none => true
  | some m => decide (m<r ∧ C.rule g m p.2)

variable {n w : ℕ} (g : Fin a) (raw : Fin n → List (Option ℕ)) (third : Fin n → List ℕ)
  (mark : Fin n → Fin w → Fin r) (hr : 0<r)
  (check : ∀ s, (raw s).length=w ∧ ((raw s).zip (third s)).all (C.checkCell g r)=true)
  (thirdLength : ∀ s, (third s).length=w)
  (markRead : ∀ s j, (mark s j).val=(third s)[j.val]!)

def CatalogRawBands.entry (s : Fin n) (j : Fin w) : Option ℕ :=
  (raw s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (check s).1.symm)

def CatalogRawBands.tag (s : Fin n) (j : Fin w) : Option (Fin r) :=
  (C.entry g raw third check s j).map fun m => ⟨m % r,Nat.mod_lt _ hr⟩

include thirdLength markRead hLabel hPaint in
theorem CatalogRawBands.zip_recognize (s : Fin n) (j : Fin w) {m : Fin r}
    (hm : C.tag g raw third hr check s j=some m) :
    UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g m (mark s j) := by
  have hj : j.val<((raw s).zip (third s)).length := by
    rw [List.length_zip,(check s).1,thirdLength s,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (check s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  let hj' : j.val<(third s).length := Nat.lt_of_lt_of_eq j.isLt (thirdLength s).symm
  have hmark : (third s)[j.val]'hj' = (mark s j).val := by
    exact (getElem!_pos (third s) j.val hj').symm.trans (markRead s j).symm
  change C.checkCell g r (C.entry g raw third check s j,((third s)[j.val]'hj'))=true at h
  rw [hmark] at h
  unfold CatalogRawBands.tag at hm
  generalize he : C.entry g raw third check s j = v at h hm
  cases v with
  | none => contradiction
  | some k =>
    have hk : k<r ∧ C.rule g k (mark s j).val := of_decide_eq_true h
    have hval : k%r=m.val := congrArg Fin.val (Option.some.inj hm)
    rw [Nat.mod_eq_of_lt hk.1] at hval
    exact C.recognize R P hLabel hPaint g (hval ▸ hk.2)

include thirdLength markRead hLabel hPaint in
theorem CatalogRawBands.zip_tangent (F : MidFrames b M)
    (x : RawVar r b → ℂ) (z : ListOf r c) (hx : ChartsAt R next F x)
    (s : Fin n) (j : Fin w) {m : Fin r} (hm : C.tag g raw third hr check s j=some m) :
    box (axis g) (middleRaw x m) (z (mark s j)) ∈
      sameRaw R next (withSplitAddress R W T P) (middleRaw x) z := by
  refine unit_origin_of_chart R P ?_ (middleRaw x) z (middleChart R F x) hx.1 hx.2 g m (mark s j) ?_
  · intro i l k hlk
    change (lab R i l).val < (lab R i k).val
    rw [hLabel,hLabel]
    exact Nat.add_lt_add_left hlk _
  · exact C.zip_recognize R P hLabel hPaint g raw third mark hr check thirdLength markRead s j hm

#print axioms CatalogRawBands.recognize
#print axioms CatalogRawBands.zip_tangent
end
end RectangularH3.SmallWide.Paired186
