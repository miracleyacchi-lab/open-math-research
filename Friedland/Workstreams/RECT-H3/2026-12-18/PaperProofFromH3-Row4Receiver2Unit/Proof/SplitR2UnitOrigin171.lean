import SplitR2UnitPair171
import SplitR1Recognize168
import SplitUnitPhysicalAny168

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

def rule2 (m e : ℕ) : Prop := m=e ∨
  (m<26 ∧ e<26 ∧ m≠e ∧ (if m<e then m else m-1)<13 ∧
    (408021897216 : ℕ).testBit (min m e)=false) ∨
  (26≤m ∧ m<e ∧ e<39 ∧ (408021897216 : ℕ).testBit m=false) ∨
  (553≤m ∧ m<567 ∧ 553≤e ∧ e<567 ∧ m≠e ∧
    (57679808 : ℕ).testBit (min m e-553)=true) ∨
  (567≤m ∧ m<e ∧ e<579 ∧ (57679808 : ℕ).testBit (m-553)=true)

instance (m e : ℕ) : Decidable (rule2 m e) := by unfold rule2; infer_instance

def lead0 : CoreBand := ⟨0,0,25,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier0 : TailBand := ⟨0,13,by decide,by decide,by decide⟩

theorem recognize2 {m e : ℕ} (h : rule2 m e) : RecognizedUnit 2 m e := by
  rcases h with h|⟨hm,he,hn,hs,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩
  · exact .ordinary h
  · apply recognize_core 2 lead0 m e
      (by change 0≤m ∧ m<26; omega) (by change 0≤e ∧ e<26; omega) hn
    · change (if m<e then m-0 else m-0-1)<13
      simpa only [Nat.sub_zero] using hs
    · intro l hl
      apply Fin.ext
      change (0+2+(if l.val<39 ∧ (408021897216 : ℕ).testBit l.val then 1 else 0)) % 15=2
      change l.val=min m e-0 at hl
      rw [if_neg]
      intro hh
      rw [Nat.sub_zero] at hl
      rw [hl,hb] at hh
      exact Bool.noConfusion hh.2
  · apply recognize_tail 2 earlier0 m e
      (by change 26≤m; omega) he (by change e<39; omega) (by decide)
    intro l hl
    apply Fin.ext
    change (0+2+(if l.val<39 ∧ (408021897216 : ℕ).testBit l.val then 1 else 0)) % 15=2
    change l.val=m-0 at hl
    rw [if_neg]
    intro hh
    rw [Nat.sub_zero] at hl
    rw [hl,hb] at hh
    exact Bool.noConfusion hh.2
  · apply recognize_core 2 lead14 m e
      (by change 553≤m ∧ m<567; omega) (by change 553≤e ∧ e<567; omega) hn
    · change (if m<e then m-553 else m-553-1)<13
      split <;> omega
    · intro l hl
      apply Fin.ext
      change (14+2+(if l.val<26 ∧ (57679808 : ℕ).testBit l.val then 1 else 0)) % 15=2
      change l.val=min m e-553 at hl
      rw [if_pos ⟨by omega,hl.symm ▸ hb⟩]
  · apply recognize_tail 2 earlier14 m e
      (by change 567≤m; omega) he (by change e<579; omega) (by decide)
    intro l hl
    apply Fin.ext
    change (14+2+(if l.val<26 ∧ (57679808 : ℕ).testBit l.val then 1 else 0)) % 15=2
    change l.val=m-553 at hl
    rw [if_pos ⟨by omega,hl.symm ▸ hb⟩]

theorem r2_zipped_checks (s : Fin 27) : (r2ThirdReceipt s).length=27 ∧
    ((r2MiddleReceipt s).zip (r2ThirdReceipt s)).all (fun p => decide (rule2 p.1 p.2))=true := by
  fin_cases s <;> decide +kernel

theorem r2_recognized (s j : Fin 27) :
    RecognizedUnit 2 (r2Block.labels s j).val (unit2Third s j).val := by
  have hj : j.val<((r2MiddleReceipt s).zip (r2ThirdReceipt s)).length := by
    rw [List.length_zip,(r2MiddleCheck s).length_eq,(r2_zipped_checks s).1,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (r2_zipped_checks s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  apply recognize2
  rw [r2_third_mark_receipt,getElem!_pos (r2ThirdReceipt s) j.val (by rw [(r2_zipped_checks s).1]; exact j.isLt)]
  exact of_decide_eq_true h

theorem r2_unit_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s j : Fin 27) :
    box (axis (2 : Fin 15)) (midRaw x (r2Block.labels s j)) (z (unit2Third s j)) ∈
      sameRaw roster next address (midRaw x) z :=
  recognized_origin 2 F x z hF hP _ _ (r2_recognized s j)

#print axioms r2_unit_origin
end
end RectangularH3.SmallWide.Split171
