import PacketReceiverChart
import PacketOverflowCommon

namespace RectangularH3.Packet.VariableReceiver
open Matrix MvPolynomial
noncomputable section
variable {P : Type*} {b c k e n r s : ℕ}

/-- Original raw polynomial coordinate map of this target's active and
exterior labels. Readers must not allocate a new coordinate copy per test. -/
def rawSlots {M : P → ℕ} (I : Labels M ⊕ Fin n ↪ Fin r)
    (Y : Matrix (Fin k) (Fin b) ℂ) (Z : Matrix (Fin e) (Fin c) ℂ) :
    Raw M n k e → MvPolynomial (Overflow.Exterior r b c) ℂ
  | (i,.inl j) => ∑ p, C (Y j p) * X (I i,.inl p)
  | (i,.inr j) => ∑ p, C (Z j p) * X (I i,.inr p)

theorem slot_surj {M : P → ℕ} (I : Labels M ⊕ Fin n ↪ Fin r)
    (Y : Matrix (Fin k) (Fin b) ℂ) (Z : Matrix (Fin e) (Fin c) ℂ)
    (hY : Function.Surjective Y.mulVec) (hZ : Function.Surjective Z.mulVec) :
    Function.Surjective (fun p : Overflow.Exterior r b c → ℂ =>
      fun i => eval p (rawSlots I Y Z i)) := by
  intro q
  choose u hu using fun i : Labels M ⊕ Fin n => hY (fun j => q (i,.inl j))
  choose v hv using fun i : Labels M ⊕ Fin n => hZ (fun j => q (i,.inr j))
  let data (i : Labels M ⊕ Fin n) (x : Fin b ⊕ Fin c) := x.elim (u i) (v i)
  let p (ix : Overflow.Exterior r b c) :=
    Function.extend I data (fun _ _ => 0) ix.1 ix.2
  refine ⟨p,?_⟩
  funext ⟨i,j⟩
  rcases j with j|j
  · have he := congrFun (hu i) j
    rw [Matrix.mulVec_apply_eq_sum] at he
    simpa [rawSlots, p, data, map_sum, I.injective.extend_apply] using he
  · have he := congrFun (hv i) j
    rw [Matrix.mulVec_apply_eq_sum] at he
    simpa [rawSlots, p, data, map_sum, I.injective.extend_apply] using he

theorem raw_chart (M : P → ℕ) (Cross : Fin s ↪ Edges M)
    (mid : Labels M ↪ Fin k) (h : ∀ p, M p≤e) (hn : k*e≤s+n)
    (I : Labels M ⊕ Fin n ↪ Fin r)
    (Y : Matrix (Fin k) (Fin b) ℂ) (Z : Matrix (Fin e) (Fin c) ℂ)
    (hY : Function.Surjective Y.mulVec) (hZ : Function.Surjective Z.mulVec) :
    Chart (fun p : Overflow.Exterior r b c → ℂ => Function.Surjective
      ((productMatrix M Cross).map (eval (fun i => eval p (rawSlots I Y Z i)))).mulVec) :=
  Overflow.chart_pullback _ (slot_surj I Y Z hY hZ) (chart M Cross mid h hn)

#print axioms raw_chart
end
end RectangularH3.Packet.VariableReceiver
