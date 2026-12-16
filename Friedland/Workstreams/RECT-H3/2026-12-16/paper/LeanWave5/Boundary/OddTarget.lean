import OddSlots
import BoundaryPlateau

/-! Exact arithmetic and actual sparse relation gluing for the odd second
normal layer. The only remaining input is the marked rank witness for one
full paired block and one full single block. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {a b c r m : ℕ}

theorem packed_grid (hm : 0 < m) (hc : c ≤ r) (hb : 2*c ≤ (r-c)*(2*m-1))
    (hr : 2*m+1 ≤ r)
    (hPair : ∀ e : Paired m ↪ Fin r,
      ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, GaleDirect e (pairCharge m) x y)
    (hSingle : ∀ e : Single m ↪ Fin r,
      ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, GaleDirect e (singleCharge m) x y) :
    GridSpan a b c r := by
  classical
  let k := (r-c)/2
  let s := (r-c)%2
  have hks : 2*k+s=r-c := by dsimp [k,s]; omega
  have hS : s ≤ 1 := by dsimp [s]; omega
  have hcap : c ≤ k*(2*(m-1)+1)+s*(m-1) := by
    have e0 : 2*(m-1)+1=2*m-1 := by omega
    rw [e0]
    rw [← hks,Nat.add_mul (2*k) s (2*m-1)] at hb
    have hh : (2*k)*(2*m-1)=2*(k*(2*m-1)) := Nat.mul_assoc .. 
    have he : s*(2*m-1)=2*(s*(m-1))+s := by
      rw [← e0,Nat.mul_add,Nat.mul_one]
      ring
    rw [hh,he] at hb
    omega
  obtain ⟨P⟩ : Nonempty (Fin c ↪ Σ g : Group k s, Slots m g) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,card_slots]; exact hcap)
  let e : Fin c ⊕ (Σ g : Group k s, Donors g) ≃ Fin r :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,card_donors,hks]
      omega)
  apply grid_of_gale_blocks e (groupWeights P) (toLabels P e)
    (fun g j u => completeCharge (m := m) g j (toFull P g u))
  · intro g
    apply restrict_witness (toFull P g) (toLabels P e g)
    · cases g with
      | inl z =>
        change Fintype.card (Paired m) ≤ Fintype.card (Fin r)
        simp only [Paired,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
        omega
      | inr z =>
        change Fintype.card (Single m) ≤ Fintype.card (Fin r)
        simp only [Single,Fintype.card_sum,Fintype.card_fin]
        omega
    · cases g with
      | inl z => exact hPair
      | inr z => exact hSingle
  · exact label_coeff P e
  · exact label_off P e
  · exact label_cover P e

theorem odd_grid_of_local (h : Strict a b c) (hE : deficit a b c = L a b+2)
    (hodd : a+b=2*m+1)
    (hPair : ∀ e : Paired m ↪ Fin (expected a b c),
      ∃ x : Fin (expected a b c) → Fin a → ℂ,
        ∃ y : Fin (expected a b c) → Fin b → ℂ, GaleDirect e (pairCharge m) x y)
    (hSingle : ∀ e : Single m ↪ Fin (expected a b c),
      ∃ x : Fin (expected a b c) → Fin a → ℂ,
        ∃ y : Fin (expected a b c) → Fin b → ℂ, GaleDirect e (singleCharge m) x y) :
    GridSpan a b c (expected a b c) := by
  let r := expected a b c
  have ha := h.first
  have hb := h.ordered₁
  have hm : 0 < m := by omega
  have hL : L a b = 2*m-1 := by unfold L; omega
  have hN : a*b = r + (2*m+1) := by
    unfold deficit at hE
    change _ - r = _ at hE
    omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hp : a*b*c ≤ (L a b+c)*r := by
    apply (_root_.ceilDiv_le_iff_le_mul (show 0 < L a b+c by unfold L; omega)).mp
    rw [← hden]
    exact le_rfl
  have hc₀ : (2*m+1)*c ≤ (2*m-1)*r := by
    rw [hN,hL,Nat.add_mul r (2*m+1) c,Nat.add_mul (2*m-1) c r,Nat.mul_comm c r] at hp
    omega
  have hc₁ : (2*m-1)*c + 2*c ≤ (2*m-1)*r := by
    conv_lhs at hc₀ => rw [show 2*m+1=(2*m-1)+2 by omega,Nat.add_mul]
    exact hc₀
  have hc : c ≤ r := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left (2*m-1) hn.le
    omega
  have hbudget : 2*c ≤ (r-c)*(2*m-1) := by
    rw [Nat.sub_mul,Nat.mul_comm r (2*m-1),Nat.mul_comm c (2*m-1)]
    omega
  have hr : 2*m+1 ≤ r := by
    have hh : 2*(a+b) ≤ a*b := by
      have h' : (a-4)*(b-4)+4*(a+b) = a*b+16 := by
        have hA : a = (a-4)+4 := by omega
        have hB : b = (b-4)+4 := by omega
        conv_rhs => rw [hA,hB]
        have he : a+b = (a-4)+(b-4)+8 := by omega
        rw [he]
        ring
      omega
    omega
  exact packed_grid hm hc hbudget hr hPair hSingle

#print axioms packed_grid
#print axioms odd_grid_of_local
end
end RectangularH3.Gale
