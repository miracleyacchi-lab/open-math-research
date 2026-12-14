import SharedComplete
open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1

/- The common quotient is zero. The first range has enough spare
labels for a split. The middle range uses the narrow-strip charts.
The last range admits the direct floor-zero construction. -/
def H1 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ u/k=0) →
    15*r≤26*b →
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
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ u/k=0) →
    26*b<15*r ∧ 4*r<7*b →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H3 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ u/k=0) →
    7*b≤4*r →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H2 := by
  intro lower strip upper b c hb hs hc r u k v j h
  by_cases hl:15*r≤26*b
  · exact lower b c hb hs hc h hl
  rcases lt_or_ge (4*r) (7*b) with ht|ht
  · exact strip b c hb hs hc h ⟨lt_of_not_ge hl,ht⟩
  · exact upper b c hb hs hc h ht
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity FourierPoles Chain
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500

theorem floor_extra : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro b c hb _ hc r u k v j h hl
  apply extra_split extra_done b c hb h.1 hc
  change 4*(k-u%k)≤3*(u%k)
  obtain ⟨_,hk,_,_,_,_,_,_,_,_⟩ := global_path_parameters b c hb (by have:=h.1;omega) hc
  have hx := (Nat.div_eq_zero_iff_lt (show 0<k from hk)).mp h.2.2.2
  rw [Nat.mod_eq_of_lt hx]
  unfold k u
  omega

theorem floor_middle : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro b c hb hs hc r u k v j _ h
  exact strip_all b c hb hs hc h.1 h.2

theorem floor_upper : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1.H3 := by
  intro b c hb _ hc r u k v j h ht
  have hs:b+2≤c:=h.1
  obtain ⟨_,_,_,hj,_,_,_,_,_,_⟩ := global_path_parameters b c hb hs hc
  have hy := (Nat.div_eq_zero_iff_lt (show 0<j from hj)).mp (h.2.1.symm.trans h.2.2.2)
  exact floor_zero b c hb hs hc ht hy

theorem floor_closed : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H2 :=
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1.main floor_extra floor_middle floor_upper
#print axioms floor_closed
#print axioms floor_extra
#print axioms floor_middle
#print axioms floor_upper
end ResearchVerification.Friedland.RectH2.CommonFloor
