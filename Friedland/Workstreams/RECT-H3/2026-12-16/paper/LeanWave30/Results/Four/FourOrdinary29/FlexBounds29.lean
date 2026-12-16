import BinLock28

/-! The asymmetric side may have one fewer middle coordinate than the
balanced Shape. The second direct projection can use the first marker's
whole coefficient block as well; the first direct one cannot. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ}

structure Flex (b k l m D J : ℕ) : Prop where
  hl : 0<l
  hm : l≤m
  hd : J≤D
  hb : k+D≤b+1
  hM : m=b+D
  small : J=0 → k≤b
  left : (J+1)*m<k*l
  right : k*l≤(J+2)*m

namespace Flex

theorem pick (hl : 0<l) (hm : l≤m) (hb : k+D≤b+1) (hM : m=b+D)
    (hs : k≤b) (lo : m<k*l) (hi : k*l≤(D+2)*m) :
    ∃ J, Flex b k l m D J := by
  let n := (k*l-1)/m
  have hp : 0<m := lt_of_lt_of_le hl hm
  have hn : 1≤n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have ha : n<D+2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have h₁ := Nat.div_mul_le_self (k*l-1) m
  have h₂ : k*l-1<(n+1)*m := (Nat.div_lt_iff_lt_mul hp).mp (by dsimp [n];omega)
  refine ⟨n-1,hl,hm,by omega,hb,hM,fun _ => hs,?_,?_⟩
  · rw [show n-1+1=n by omega]
    unfold n
    omega
  · rw [show n-1+2=n+1 by omega]
    omega

variable (H : Flex b k l m D J)
include H

theorem positive : 0<m := lt_of_lt_of_le H.hl H.hm

theorem floor_lt {j : ℕ} (hj : j≤J+1) : start m l j<k :=
  (Nat.div_lt_iff_lt_mul H.hl).mpr ((Nat.mul_le_mul_right m hj).trans_lt H.left)

theorem regular (j : ℕ) (hj : j≤J) :
    width k l m j + start m l j = start m l (j+1)+1 := by
  have h0 := H.floor_lt (show j≤J+1 by omega)
  have h1 := H.floor_lt (show j+1≤J+1 by omega)
  have h2 := start_mono m l (show j≤j+1 by omega)
  unfold width cut
  omega

theorem final_width :
    width k l m (J+1)+start m l (J+1)=k := by
  have h0 := H.floor_lt (le_refl (J+1))
  have h1 : k≤start m l (J+1+1) := (Nat.le_div_iff_mul_le H.hl).mpr H.right
  unfold width cut
  omega

theorem stride (j : ℕ) (hj : j≤J) :
    m/l+1≤width k l m j ∧ width k l m j≤m/l+2 := by
  have hw := H.regular j hj
  unfold start at hw
  rw [Nat.succ_mul,Nat.add_div H.hl] at hw
  split at hw <;> omega

theorem q_pos : 1≤m/l := (Nat.le_div_iff_mul_le H.hl).mpr (by simpa using H.hm)

theorem initial_room :
    Shape.initial b l m J + (start m l J + J)=b ∧
    width k l m (J+1)≤Shape.initial b l m J ∧ 0<Shape.initial b l m J := by
  have ha := H.regular J le_rfl
  have hb := H.final_width
  have hc := H.stride J le_rfl
  have hd := H.q_pos
  have he := H.floor_lt (le_refl (J+1))
  have hf := H.hb
  have hg := H.hd
  unfold Shape.initial
  omega

theorem prefix_sum (n : ℕ) (hn : n≤J) :
    ∑ j ∈ Finset.range n, width k l m j = start m l n + n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have := H.regular n (by omega)
    omega

#print axioms pick
#print axioms initial_room
end Flex
end
end RectangularH3.Four.Bins
