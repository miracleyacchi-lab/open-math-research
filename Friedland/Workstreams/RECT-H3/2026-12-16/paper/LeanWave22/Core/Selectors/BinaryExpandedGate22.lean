import BinarySteinerGate22
import PencilSteinerExpandedGrid

namespace RectangularH3.ShortPencil.Steiner

def expandedCharge (a b t : ℕ) : ℕ :=
  let z := (a-t)%3+(b-t)%3
  if z≤2 then 0 else z

def ExpandedBinaryGate (a b c r : ℕ) : Prop :=
  0<c ∧ c%3=0 ∧ 7≤sliceCap a b c r ∧
    let t := binaryHead (sliceCap a b c r)
    3*(a*b)+expandedCharge a b t≤3*r+t*L a b

instance (a b c r : ℕ) : Decidable (ExpandedBinaryGate a b c r) := by
  unfold ExpandedBinaryGate
  infer_instance

def ExpandedBinaryCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  ExpandedBinaryGate a b c r ∨ ExpandedBinaryGate a c b r ∨ ExpandedBinaryGate b c a r

instance (a b c : ℕ) : Decidable (ExpandedBinaryCertified a b c) := by
  unfold ExpandedBinaryCertified
  infer_instance

theorem expanded_binary_grid_gate {a b c r : ℕ} (h : ExpandedBinaryGate a b c r) :
    GridSpan a b c r := by
  obtain ⟨hc,hc3,h7,hcost⟩ := h
  let cap := sliceCap a b c r
  let e := binaryExponent cap
  let t := binaryHead cap
  let k := (e-3)/2
  let n := c/3
  obtain ⟨he,heodd⟩ := binary_exponent_valid h7
  have heq : e=2*k+3 := by
    change 3≤e at he
    change e%2=1 at heodd
    dsimp [k]; omega
  have hT : t=2^(2*k+3)-1 := by change 2^e-1=2^(2*k+3)-1;rw [heq]
  have hsT : 3*binaryS k+1=t := (binary_order k).trans hT.symm
  obtain ⟨hla,hlb,hm⟩ := cap_spec (a:=a) (b:=b) (c:=c) (r:=r)
    (t:=t) (by omega) (binary_head_le_cap cap)
  let d := (a-t)/3
  let f := (b-t)/3
  let i := (a-t)%3
  let j := (b-t)%3
  have hA : a=t+3*d+i := by dsimp [d,i];omega
  have hB : b=t+3*f+j := by dsimp [f,j];omega
  have hN : 3*n=c := by dsimp [n];omega
  have hm' : n*(3*binaryS k+1)≤r := by rw [hsT];exact hm
  change 3*(a*b)+(if i+j≤2 then 0 else i+j)≤3*r+t*L a b at hcost
  by_cases hsmall : i+j≤2
  · rw [if_pos hsmall,Nat.add_zero] at hcost
    have H := grid_expanded_le_two (d:=d) (f:=f) (p:=i) (q:=j) (n:=n) (r:=r)
      (binaryS_pos k) (projectiveDesign k) hm' hsmall
      (by rw [hsT,←hA,←hB];exact hcost)
    rwa [hsT,←hA,←hB,hN] at H
  · rw [if_neg hsmall] at hcost
    have H := grid_expanded (d:=d) (f:=f) (p:=i) (q:=j) (n:=n) (r:=r)
      (binaryS_pos k) (projectiveDesign k) hm'
      (by rw [hsT,←hA,←hB];exact hcost)
    rwa [hsT,←hA,←hB,hN] at H

theorem expanded_binary_certified_grid {a b c : ℕ}
    (h : ExpandedBinaryCertified a b c) : GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact expanded_binary_grid_gate h
  · exact Boundary.Matching.swap_last (expanded_binary_grid_gate h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (expanded_binary_grid_gate h))

#print axioms expanded_binary_grid_gate
#print axioms expanded_binary_certified_grid
end RectangularH3.ShortPencil.Steiner
