import RectangularH2

open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1

/- With a = u % k and g = k - a the non-critical side has enough
extra labels in a split into two partial blocks. The other side is
the common-pole construction on the unsplit problem. -/
def H1 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ 0<u/k) →
    4*(k-u%k) ≤ 3*(u%k) →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H2 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ 0<u/k) →
    3*(u%k) < 4*(k-u%k) →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  intro large small b c hb hs hc r u k v j h
  rcases le_or_gt (4*(k-u%k)) (3*(u%k)) with h₁|h₂
  · exact large b c hb hs hc h h₁
  · exact small b c hb hs hc h h₂

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1


namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity
  FourierPoles Chain
set_option maxHeartbeats 5500000
set_option maxRecDepth 7800

theorem positive_extra_labels : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1.H1 := by
  intro b c hb _ hc r u k R J h gate
  exact extra_split extra_done b c hb h.1 hc gate

theorem positive_shared_poles : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro b c hb _ hc r u k R J claim h
  obtain ⟨hs,he,_,hd⟩:=claim
  obtain ⟨_,hk,_,hJ,hq,hb',hp,hc',_,hS⟩:=global_path_parameters b c hb (by omega) hc
  change 0<k at hk
  change 0<J at hJ
  change r=3*u+2*k at hq
  change r=3*R+J at hp
  change BoundedWitness b c r
  apply bounded_of_complex
  apply full_owner_witness

  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hJ
  apply positive_moving_block opposite_done (u/k) (u%k) (k-u%k) (R%J) (J-R%J) b c r hd
    (Nat.sub_pos_of_lt (Nat.mod_lt u hk)) h (Nat.sub_pos_of_lt (Nat.mod_lt R hJ))
    _ _ _ _ hS
  · rw [hl',hl];exact hq
  · rw [hl',hl];exact hb'
  · rw [he,ht',ht];exact hp
  · rw [he,ht',ht];exact hc'

#print axioms positive_extra_labels
#print axioms positive_shared_poles
end ResearchVerification.Friedland.RectH2.CommonFloor
