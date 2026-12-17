import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! NEAR12 §1: insert each zero-padded packet in decreasing order of
weights against increasing order of the current slot loads. The spread
never exceeds the single-packet bound. The inverse permutation assigns
all packet labels to distinct actual slots. -/
namespace RectangularH3.SmallWide.Near131
open Finset

def Spread {e : ℕ} (load : Fin e → ℕ) (H : ℕ) : Prop :=
  ∀ i j, load i ≤ load j+H

noncomputable def align {e : ℕ} (load w : Fin e → ℕ) : Equiv.Perm (Fin e) :=
  let s := Tuple.sort load
  let t := Tuple.sort (fun i => OrderDual.toDual (w i))
  s.symm.trans t

noncomputable def addPacket {e : ℕ} (load w : Fin e → ℕ) : Fin e → ℕ :=
  fun i => load i + w (align load w i)

theorem addPacket_spread {e H : ℕ} (load w : Fin e → ℕ)
    (hload : Spread load H) (hw : ∀ i, w i ≤ H) :
    Spread (addPacket load w) H := by
  let s := Tuple.sort load
  let t := Tuple.sort (fun i => OrderDual.toDual (w i))
  have h₁ : Monotone (fun k => load (s k)) := Tuple.monotone_sort load
  have h₂ : Antitone (fun k => w (t k)) :=
    Tuple.monotone_sort (α := ℕᵒᵈ) (fun i => OrderDual.toDual (w i))
  intro i j
  obtain ⟨i,rfl⟩ := s.surjective i
  obtain ⟨j,rfl⟩ := s.surjective j
  have he (x : Fin e) : align load w (s x) = t x := by
    simp [align,s,t]
  simp only [addPacket,he]
  have hbs := hload (s i) (s j)
  have hbi := hw (t i)
  rcases le_total i j with hij | hji
  · have h : load (s i) ≤ load (s j) := h₁ hij
    omega
  · have h : w (t i) ≤ w (t j) := h₂ hji
    omega

theorem addPacket_sum {e : ℕ} (load w : Fin e → ℕ) :
    (∑ i, addPacket load w i) = (∑ i, load i) + ∑ i, w i := by
  simp only [addPacket,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (align load w) w]

noncomputable def applyPackets {e : ℕ} (load : Fin e → ℕ)
    (packets : List (Fin e → ℕ)) : Fin e → ℕ :=
  match packets with
  | [] => load
  | w::ws => applyPackets (addPacket load w) ws

theorem applyPackets_spread_sum {e H : ℕ} (packets : List (Fin e → ℕ))
    (load : Fin e → ℕ) (hload : Spread load H)
    (hw : ∀ p ∈ packets, ∀ i, p i ≤ H) :
    Spread (applyPackets load packets) H ∧
      (∑ i, applyPackets load packets i) =
        (∑ i, load i) + (packets.map (fun w => ∑ i, w i)).sum := by
  induction packets generalizing load with
  | nil => simpa [applyPackets] using hload
  | cons w ws ih =>
    have hfirst := addPacket_spread load w hload (hw w (by simp))
    have hrest : ∀ p ∈ ws, ∀ i, p i ≤ H := fun p hp => hw p (by simp [hp])
    obtain ⟨hs,hm⟩ := ih (addPacket load w) hfirst hrest
    refine ⟨hs,?_⟩
    simp only [applyPackets,List.map_cons,List.sum_cons]
    rw [hm,addPacket_sum,Nat.add_assoc]

theorem spread_le_capacity {e K H : ℕ} {load : Fin e → ℕ}
    (hspread : Spread load H) (htotal : (∑ i, load i) + e*H ≤ e*K) :
    ∀ i, load i ≤ K := by
  intro i
  have hv : (∑ _ : Fin e, load i) ≤ ∑ j : Fin e, (load j+H) :=
    Finset.sum_le_sum (fun j _ => hspread i j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    Finset.sum_add_distrib] at hv
  by_contra! h
  have he : 0 < e := Nat.zero_lt_of_lt i.isLt
  have hstrict := Nat.mul_lt_mul_of_pos_left h he
  omega

/-- The algorithm in NEAR12 §1, including the finite assignment rather
than just a total token count. Each packet's actual input coordinate
goes to the inverse alignment permutation; padding consumes spare slots. -/
theorem receiver_capacity {e H K : ℕ} (packets : List (Fin e → ℕ))
    (hw : ∀ p ∈ packets, ∀ i, p i ≤ H)
    (hbudget : (packets.map (fun w => ∑ i, w i)).sum + e*H ≤ e*K) :
    ∀ i, applyPackets (fun _ => 0) packets i ≤ K := by
  have hzero : Spread (fun _ : Fin e => 0) H := by intro i j; simp
  obtain ⟨hs,hm⟩ := applyPackets_spread_sum packets _ hzero hw
  apply spread_le_capacity hs
  simpa only [hm,Finset.sum_const_zero,zero_add] using hbudget

#print axioms addPacket_spread
#print axioms addPacket_sum
#print axioms applyPackets_spread_sum
#print axioms receiver_capacity
end RectangularH3.SmallWide.Near131
