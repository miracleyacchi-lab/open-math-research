import BinWidths28

/-! The last two nonempty bins are the two direct arms. Every earlier
bin has padded width q+1 or q+2. The *last* direct arm is placed on the
same first-factor direction as the deformation, leaving a silent guard
coordinate immediately before the first derivative block. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ}

structure Shape (b k l m D J : ℕ) : Prop where
  hl : 0<l
  hm : l≤m
  hd : J≤D
  hb : b=k+D
  hM : m=b+D
  left : (J+1)*m<k*l
  right : k*l≤(J+2)*m

namespace Shape

theorem exists_shape (hl : 0<l) (hm : l≤m) (hb : b=k+D) (hM : m=b+D)
    (lo : m<k*l) (hi : k*l≤(D+2)*m) :
    ∃ J, Shape b k l m D J := by
  let n := (k*l-1)/m
  have hp : 0<m := lt_of_lt_of_le hl hm
  have hn : 1≤n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have ha : n<D+2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have h₁ := Nat.div_mul_le_self (k*l-1) m
  have h₂ : k*l-1<(n+1)*m := (Nat.div_lt_iff_lt_mul hp).mp (by dsimp [n];omega)
  refine ⟨n-1,hl,hm,by omega,hb,hM,?_,?_⟩
  · rw [show n-1+1=n by omega]
    unfold n
    omega
  · rw [show n-1+2=n+1 by omega]
    omega

def initial (b l m J : ℕ) := b-(start m l J + J)
def first (b l m J j : ℕ) := initial b l m J + start m l j + 2*j

variable (H : Shape b k l m D J)
include H

theorem positive : 0<m := lt_of_lt_of_le H.hl H.hm

theorem floor_lt {j : ℕ} (hj : j≤J+1) : start m l j<k :=
  (Nat.div_lt_iff_lt_mul H.hl).mpr ((Nat.mul_le_mul_right m hj).trans_lt H.left)

theorem regular_width (j : ℕ) (hj : j≤J) :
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
  have hw := H.regular_width j hj
  unfold start at hw
  rw [Nat.succ_mul,Nat.add_div H.hl] at hw
  split at hw <;> omega

theorem initial_room :
    initial b l m J + (start m l J + J)=b ∧
    width k l m (J+1)+1≤ initial b l m J ∧ width k l m J≤ initial b l m J := by
  have ha := H.regular_width J le_rfl
  have hb := H.final_width
  have hc := H.stride J le_rfl
  have hd : 1≤m/l := (Nat.le_div_iff_mul_le H.hl).mpr (by simpa using H.hm)
  have he := H.floor_lt (le_refl (J+1))
  have hf := H.hb
  have hg := H.hd
  unfold initial
  omega

theorem prefix_sum (n : ℕ) (hn : n≤J) :
    ∑ j ∈ Finset.range n, width k l m j = start m l n + n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have := H.regular_width n (by omega)
    omega

theorem first_step (j : ℕ) (hj : j≤J) :
    first b l m J (j+1)=first b l m J j + width k l m j + 1 := by
  have := H.regular_width j hj
  unfold first
  omega

theorem first_end : first b l m J J=b+J := by
  have := H.initial_room.1
  unfold first
  omega

#print axioms exists_shape
#print axioms stride
#print axioms initial_room
end Shape
end
end RectangularH3.Four.Bins
