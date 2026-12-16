import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Mechanical words on two cyclic axes. At each edge a pulse
selects one actual coordinate arm, not a formal dimension credit. -/
namespace RectangularH3.Wide29.Pulse
variable {b c r s i j n : ℕ}

def mark (b r i : ℕ) : Prop := i*r/b < (i+1)*r/b

def axis (hb : 0<b) (u : ℕ) : Fin b := ⟨u%b,Nat.mod_lt _ hb⟩
def hit (hb : 0<b) (t : Fin r) : Fin b :=
  axis hb ((b*(t.val+1)-1)/r)

theorem step (hb : 0<b) (hr : r≤b) (i : ℕ) :
    i*r/b ≤ (i+1)*r/b ∧ (i+1)*r/b ≤ i*r/b+1 := by
  rw [Nat.succ_mul]
  refine ⟨Nat.div_le_div_right (Nat.le_add_right _ _),?_⟩
  exact (Nat.div_le_div_right (Nat.add_le_add_left hr (i*r)) (c:=b)).trans_eq
    (Nat.add_div_right _ hb)

theorem recur (hb : 0<b) (h : mark b r i) : mark b r (i%b) := by
  unfold mark at h ⊢
  let u := i/b
  have e : i%b+b*u=i := Nat.mod_add_div _ _
  have hj (z : ℕ) : (z+b*u)*r/b=z*r/b+u*r := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul_div_left _ _ hb]
  have h₁ := hj (i%b)
  have h₂ := hj (i%b+1)
  rw [e] at h₁
  rw [show i%b+1+b*u=i+1 by omega] at h₂
  omega

theorem covers (hb : 0<b) (h : mark b r i) : ∃ t : Fin r, hit hb t=axis hb i := by
  let j := i%b
  have hj : j<b := Nat.mod_lt i hb
  have h₁ : j*r/b<(j+1)*r/b := recur hb h
  have h₂ : (j+1)*r/b≤r :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ (show j+1≤b by omega))).trans_eq
      (Nat.mul_div_cancel_left _ hb)
  let t : Fin r := ⟨j*r/b,by omega⟩
  have ht : t.val=j*r/b := rfl
  have h₃ := Nat.lt_mul_div_succ (j*r) hb
  have h₄ := (Nat.mul_le_mul_left b (show j*r/b+1≤(j+1)*r/b by omega)).trans
    (Nat.mul_div_le _ _)
  have hr : 0<r := by omega
  have e : (b*(t.val+1)-1)/r=j := by
    rw [ht]
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.succ_eq_add_one];omega)
    · exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  refine ⟨t,?_⟩
  apply Fin.ext
  change ((b*(t.val+1)-1)/r)%b=j
  rw [e,Nat.mod_eq_of_lt hj]

theorem abundance (hb : 0<b) (hc : 0<c) (hv : b*c≤r*c+s*b) (i j n : ℕ) :
    i*r/b+j*s/c+n ≤ (i+n)*r/b+(j+n)*s/c+1 := by
  have h₀ : n<n*r/b+n*s/c+2 := by
    apply Nat.lt_of_mul_lt_mul_right
      (a:=b*c)
    calc
      _ ≤ n*(r*c+s*b) := Nat.mul_le_mul_left _ hv
      _ = n*r*c+n*s*b := by ring
      _ < b*(n*r/b+1)*c+c*(n*s/c+1)*b := Nat.add_lt_add
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ _ hb) hc)
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ _ hc) hb)
      _ = _ := by ring
  have h₁ := @Nat.div_add_div_le_add_div (i*r) (n*r) b
  have h₂ := @Nat.div_add_div_le_add_div (j*s) (n*s) c
  rw [Nat.add_mul i n,Nat.add_mul j n]
  omega

theorem full_turn (hb : 0<b) (hc : 0<c) (hv : b*c≤r*c+s*b) (i j : ℕ) :
    i*r/b+j*s/c+b*c ≤ (i+b*c)*r/b+(j+b*c)*s/c := by
  rw [Nat.add_mul i,Nat.add_mul j,show b*c*r=b*(r*c) by ring,
    show b*c*s=c*(s*b) by ring,Nat.add_mul_div_left _ _ hb,Nat.add_mul_div_left _ _ hc]
  omega

#print axioms step
#print axioms covers
#print axioms abundance
#print axioms full_turn
end RectangularH3.Wide29.Pulse
