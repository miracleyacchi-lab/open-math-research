import PairedOrdinaryRecognize187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
noncomputable section

def cap188 (o : Fin 16) := mass o - (71 - mass (next o))

def core188 (o : Fin 16) : CoreBand 71 mass next coreWidth tailWidth :=
  ⟨o,0,coreWidth o-1,cap188 o, by fin_cases o <;> decide +kernel,
    by fin_cases o <;> decide +kernel, by fin_cases o <;> decide +kernel,
    Or.inl ⟨rfl,by fin_cases o <;> decide +kernel⟩⟩

def tail188 (o : Fin 16) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨o,cap188 o, by fin_cases o <;> decide +kernel,
    by fin_cases o <;> decide +kernel, by fin_cases o <;> decide +kernel⟩

def inkIndex (o : Fin 16) (j : ℕ) : ℕ :=
  (o.val+2+(if j<coreWidth o+tailWidth o ∧ (inkMask o).testBit j=true then 1 else 0))%16

def byCore (g o : Fin 16) (m e : ℕ) : Prop :=
  start o≤m ∧ m<start o+coreWidth o ∧ start o≤e ∧ e<start o+coreWidth o ∧ m≠e ∧
    (if m<e then m-start o else m-start o-1)<cap188 o ∧
    inkIndex o (min m e-start o)=g.val

def byTail (g o : Fin 16) (m e : ℕ) : Prop :=
  start o+coreWidth o≤m ∧ m<e ∧ e<start o+coreWidth o+tailWidth o ∧
    inkIndex o (m-start o)=g.val

def owner188 (e : ℕ) : Fin 16 := ⟨min (e/43) 15, by omega⟩

def rawRule188 (g : Fin 16) (m e : ℕ) : Prop :=
  m=e ∨ byCore g (owner188 e) m e ∨ byTail g (owner188 e) m e

instance (g : Fin 16) (m e : ℕ) : Decidable (rawRule188 g m e) := by
  unfold rawRule188 byCore byTail
  infer_instance

theorem coreWidth_eq188 (o : Fin 16) : coreWidth o-1+1=coreWidth o := by
  fin_cases o <;> decide +kernel

theorem tailWidth_le188 (o : Fin 16) : tailWidth o≤cap188 o := by
  fin_cases o <;> decide +kernel

theorem recognize188 (g : Fin 16) {m e : Fin 689} (h : rawRule188 g m.val e.val) :
    UnitOrigin (b:=71) (next:=next) (W:=coreWidth) (T:=tailWidth) roster ink g m e := by
  let o := owner188 e.val
  rcases h with h|⟨hm,hm',he,he',hne,hp,hb⟩|⟨hm,he,he',hb⟩
  · have hm : m=e := Fin.ext h
    rw [hm]
    exact .ordinary g e
  · have hw := coreWidth_eq188 o
    apply unit_recognize_core roster ink start labelVal g (core188 o) m e
    · change start o+0≤m.val ∧ m.val<start o+0+(coreWidth o-1+1)
      simpa only [Nat.add_zero,hw] using And.intro hm hm'
    · change start o+0≤e.val ∧ e.val<start o+0+(coreWidth o-1+1)
      simpa only [Nat.add_zero,hw] using And.intro he he'
    · exact hne
    · simpa only [core188,Nat.add_zero] using hp
    · intro l hl
      apply Fin.ext
      change inkIndex o l.val=g.val
      rw [hl]
      exact hb
  · apply unit_recognize_tail roster ink start labelVal g (tail188 o) m e hm he he'
    · exact tailWidth_le188 o
    · intro l hl
      apply Fin.ext
      change inkIndex o l.val=g.val
      rw [hl]
      exact hb

def checkRaw188 (g : Fin 16) (p : Option ℕ × ℕ) : Bool :=
  match p.1 with
  | none => true
  | some m => decide (m<689 ∧ rawRule188 g m p.2)

variable {n w : ℕ}
variable (g : Fin 16) (raw : Fin n → List (Option ℕ)) (third : Fin n → List ℕ)
variable (mark : Fin n → Fin w → Fin 689)
variable (check : ∀ s, (raw s).length=w ∧ ((raw s).zip (third s)).all (checkRaw188 g)=true)
variable (thirdLength : ∀ s, (third s).length=w)
variable (markRead : ∀ s j, (mark s j).val=(third s)[j.val]!)

def rawEntry188 (s : Fin n) (j : Fin w) : Option ℕ :=
  (raw s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (check s).1.symm)

def rawMiddle188 (s : Fin n) (j : Fin w) : Option (Fin 689) :=
  (rawEntry188 g raw third check s j).map fun m => ⟨m % 689,Nat.mod_lt _ (by decide)⟩

include thirdLength markRead in
theorem raw_recognized188 (s : Fin n) (j : Fin w) {m : Fin 689}
    (hm : rawMiddle188 g raw third check s j=some m) :
    UnitOrigin (b:=71) (next:=next) (W:=coreWidth) (T:=tailWidth)
      roster ink g m (mark s j) := by
  have hj : j.val<((raw s).zip (third s)).length := by
    rw [List.length_zip,(check s).1,thirdLength s,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (check s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  let hj' : j.val<(third s).length := Nat.lt_of_lt_of_eq j.isLt (thirdLength s).symm
  have hmark : (third s)[j.val]'hj' = (mark s j).val := by
    exact (getElem!_pos (third s) j.val hj').symm.trans (markRead s j).symm
  change checkRaw188 g (rawEntry188 g raw third check s j,((third s)[j.val]'hj'))=true at h
  rw [hmark] at h
  unfold rawMiddle188 at hm
  generalize he : rawEntry188 g raw third check s j = v at h hm
  cases v with
  | none => contradiction
  | some k =>
    have hk : k<689 ∧ rawRule188 g k (mark s j).val := of_decide_eq_true h
    have hval : k%689=m.val := congrArg Fin.val (Option.some.inj hm)
    rw [Nat.mod_eq_of_lt hk.1] at hval
    exact recognize188 g (hval ▸ hk.2)

include thirdLength markRead in
theorem raw_origin188 (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin n) (j : Fin w) {m : Fin 689} (hm : rawMiddle188 g raw third check s j=some m) :
    box (axis g) (y m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  unit_origin_of_chart roster ink orderedRoster y z H hH hP g m (mark s j)
    (raw_recognized188 g raw third mark check thirdLength markRead s j hm)

#print axioms recognize188
#print axioms raw_origin188
end
end RectangularH3.SmallWide.Paired186.Ordinary
