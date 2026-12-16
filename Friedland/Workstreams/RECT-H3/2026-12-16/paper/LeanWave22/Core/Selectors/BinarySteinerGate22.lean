import BinaryHeadArith22
import PencilSteinerProjective
import PencilWideGate

namespace RectangularH3.ShortPencil.Steiner

def sliceCap (a b c r : ℕ) : ℕ := min (min a b) (r/(c/3))

def BinaryGate (a b c r : ℕ) : Prop :=
  a%3=1 ∧ b%3=1 ∧ 0<c ∧ c%3=0 ∧ 7≤sliceCap a b c r ∧
  3*(a*b)≤3*r+binaryHead (sliceCap a b c r)*L a b

instance (a b c r : ℕ) : Decidable (BinaryGate a b c r) := by
  unfold BinaryGate
  infer_instance

def BinaryCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  BinaryGate a b c r ∨ BinaryGate a c b r ∨ BinaryGate b c a r

instance (a b c : ℕ) : Decidable (BinaryCertified a b c) := by
  unfold BinaryCertified
  infer_instance

theorem cap_spec {a b c r t : ℕ} (hn : 0<c/3) (ht : t≤sliceCap a b c r) :
    t≤a ∧ t≤b ∧ (c/3)*t≤r := by
  have ht' := ht.trans (min_le_left (min a b) (r/(c/3)))
  have h := ht.trans (min_le_right (min a b) (r/(c/3)))
  have hh := (Nat.le_div_iff_mul_le hn).mp h
  exact ⟨ht'.trans (min_le_left _ _),ht'.trans (min_le_right _ _),
    by simpa only [Nat.mul_comm t (c/3)] using hh⟩

/-- A constant-size selector maximizes the admissible binary head size;
any smaller admissible head that meets the cost bound can be replaced. -/
theorem binary_gate_of_witness {a b c r k : ℕ} (ha : a%3=1) (hb : b%3=1)
    (hc : 0<c) (hc3 : c%3=0) (hf : 2^(2*k+3)-1≤sliceCap a b c r)
    (hp : 3*(a*b)≤3*r+(2^(2*k+3)-1)*L a b) : BinaryGate a b c r := by
  have hm := binary_head_max (j:=2*k+3) (by omega) hf
  have hpow : 2^3 ≤ (2:ℕ)^(2*k+3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have h7 : 7≤sliceCap a b c r := by calc
    _ = (2:ℕ)^3-1 := rfl
    _ ≤ 2^(2*k+3)-1 := Nat.sub_le_sub_right hpow 1
    _ ≤ _ := hf
  exact ⟨ha,hb,hc,hc3,h7,hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)⟩

theorem binary_grid_gate {a b c r : ℕ} (h : BinaryGate a b c r) : GridSpan a b c r := by
  obtain ⟨ha,hb,hc,hc3,h7,hcost⟩ := h
  let cap := sliceCap a b c r
  let q := binaryExponent cap
  let t := binaryHead cap
  let k := (q-3)/2
  let n := c/3
  obtain ⟨hq,hodd⟩ := binary_exponent_valid h7
  have hqeq : q=2*k+3 := by
    change 3≤q at hq
    change q%2=1 at hodd
    dsimp [k]; omega
  have hT : t=2^(2*k+3)-1 := by change 2^q-1=2^(2*k+3)-1; rw [hqeq]
  have hmod : t%3=1 := by rw [hT,← binary_order k]; omega
  obtain ⟨hla,hlb,hm⟩ := cap_spec (a:=a) (b:=b) (c:=c) (r:=r)
    (t:=t) (by omega) (binary_head_le_cap cap)
  let d := (a-t)/3
  let f := (b-t)/3
  have hA : a=t+3*d := by dsimp [d];omega
  have hB : b=t+3*f := by dsimp [f];omega
  have hN : 3*n=c := by dsimp [n];omega
  have hp : n*(2^(2*k+3)-1)≤r := by rw [←hT];exact hm
  have hcost' : 3*((2^(2*k+3)-1+3*d)*(2^(2*k+3)-1+3*f))≤
      3*r+(2^(2*k+3)-1)*L (2^(2*k+3)-1+3*d) (2^(2*k+3)-1+3*f) := by
    rw [←hT,←hA,←hB]
    exact hcost
  have H := grid_projective k d f n r hp hcost'
  rwa [←hT,←hA,←hB,hN] at H

theorem binary_certified_grid {a b c : ℕ} (h : BinaryCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact binary_grid_gate h
  · exact Boundary.Matching.swap_last (binary_grid_gate h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (binary_grid_gate h))

#print axioms binary_gate_of_witness
#print axioms binary_certified_grid
end RectangularH3.ShortPencil.Steiner
