import Std

namespace Erdos1052.PacketIncidence

variable {K : Type} [OfNat K 0] [OfNat K 1] [Mul K]

def coordinateProduct {ι : Type} (x : ι → K) : List ι → K
  | [] => 1
  | i :: rest => x i * coordinateProduct x rest

theorem product_zero_iff {ι : Type} (oneNZ : (1 : K) ≠ 0)
    (mulZero : ∀ a b : K, a*b = 0 ↔ a=0 ∨ b=0) (x : ι → K) (edge : List ι) :
    coordinateProduct x edge = 0 ↔ ∃ i ∈ edge, x i = 0 := by
  induction edge with
  | nil => simp [coordinateProduct, oneNZ]
  | cons i rest ih =>
    simp [coordinateProduct, mulZero, ih]

/-- For each multiplicity-listed packet, in any projective solution,
its edge meets the zero coordinates iff it meets the infinity coordinates.
The same multiplication argument holds over any integral domain. -/
theorem same_hits {ι : Type} (oneNZ : (1 : K) ≠ 0)
    (mulZero : ∀ a b : K, a*b = 0 ↔ a=0 ∨ b=0) (x z : ι → K) (edge : List ι)
    (h : coordinateProduct x edge = coordinateProduct z edge) :
    (∃ i ∈ edge, x i = 0) ↔ (∃ i ∈ edge, z i = 0) := by
  rw [← product_zero_iff oneNZ mulZero, ← product_zero_iff oneNZ mulZero, h]

def Separates {ι : Type} (edges : List (List ι)) : Prop :=
  ∀ (P Q : ι → Prop), (∃ i, P i) → (∃ i, Q i) →
    (∀ i, P i → ¬ Q i) →
    ¬ (∀ e ∈ edges, (∃ i ∈ e, P i) ↔ (∃ i ∈ e, Q i))

theorem no_infinity {ι : Type} (oneNZ : (1 : K) ≠ 0)
    (mulZero : ∀ a b : K, a*b = 0 ↔ a=0 ∨ b=0)
    (edges : List (List ι)) (x z : ι → K)
    (sep : Separates edges)
    (cover : ∀ i, ∃ e ∈ edges, i ∈ e)
    (projective : ∀ i, z i = 0 → x i ≠ 0)
    (packet : ∀ e ∈ edges, coordinateProduct x e = coordinateProduct z e) :
    ∀ i, z i ≠ 0 := by
  intro i hi
  obtain ⟨edge,he,hiE⟩ := cover i
  have hits := fun (e : List ι) (h : e ∈ edges) => same_hits oneNZ mulZero x z e (packet e h)
  obtain ⟨j,hj,hx⟩ := (hits edge he).mpr ⟨i,hiE,hi⟩
  exact sep (fun u => z u = 0) (fun u => x u = 0) ⟨i,hi⟩ ⟨j,hx⟩
    projective (fun e h => (hits e h).symm)

#print axioms product_zero_iff
#print axioms same_hits
#print axioms no_infinity

end Erdos1052.PacketIncidence
