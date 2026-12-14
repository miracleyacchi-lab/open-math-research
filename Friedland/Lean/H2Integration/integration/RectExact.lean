import RectFrontier
import BothReductions

namespace ResearchVerification.Friedland.RectH2.FourierPoles
open OrderedPathWitness DenseSupportWitness
set_option maxHeartbeats 1000000

/-- The two current branches. The ceiling rank and the integer grid are
those of the original target. These conditions are not assumptions of upper. -/
def MissingZero : Prop := ∀ b c : ℕ, 5 ≤ b → b+1<c → c<2*(b-1) →
    let r := expected b c
    5*b<3*r → 4*r<7*b → 3*r<4*c → 5*c<4*r →
    r < (7*b-4*r)*(4*c-3*r) → BoundedWitness b c r

theorem zero_iff :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H2 ↔
    MissingZero := by
  constructor
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅
    have hx : 2*b-r<2*r-3*b := by omega
    have hy : r-c<3*c-2*r := by omega
    apply H b c hb (by omega) hc
    change b+1<c ∧ (2*b-r)/(2*r-3*b)=(r-c)/(3*c-2*r) ∧
      r<((2*b-r)%(2*r-3*b))*((3*c-2*r)-(r-c)%(3*c-2*r)) ∧ (2*b-r)/(2*r-3*b)=0
    rw [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
        show 3*c-2*r-(r-c)=4*c-3*r by omega]
    exact ⟨hs,rfl,h₅.trans_le (Nat.mul_le_mul_right _ (by omega)),rfl⟩
  · intro H b c hb hbc hc
    let r := expected b c
    change (b+1<c ∧ (2*b-r)/(2*r-3*b)=(r-c)/(3*c-2*r) ∧
      r<((2*b-r)%(2*r-3*b))*((3*c-2*r)-(r-c)%(3*c-2*r)) ∧
      (2*b-r)/(2*r-3*b)=0) → BoundedWitness b c r
    rintro ⟨hs,he,_,hf⟩
    obtain ⟨_,hk,_,hj,_,_,_,_,_,_⟩ := global_path_parameters b c hb (by omega) hc
    have hx := (Nat.div_eq_zero_iff_lt (show 0<2*r-3*b from hk)).mp hf
    have hy := (Nat.div_eq_zero_iff_lt (show 0<3*c-2*r from hj)).mp (he.symm.trans hf)
    by_cases h₂ : 7*b≤4*r
    · exact upper b c hb hbc hc h₂
    by_cases h₄ : 4*r≤5*c
    · exact bounded_of_complex (direct_floor_zero_aligned b c hb (by omega) hc
        hx hy (by omega) (by omega))
    by_cases Hfit : (7*b-4*r)*(4*c-3*r) ≤ r
    · apply SelectedPole.direct b c hb (by omega) hc ⟨hx,hy⟩
      unfold SelectedPole.cost
      have e₁ : (LocalParameters.A b r).toNat=2*b-r := by
        unfold LocalParameters.A LocalParameters.leftU; omega
      have e₂ : (LocalParameters.G b r).toNat=3*r-5*b := by
        unfold LocalParameters.G LocalParameters.A LocalParameters.leftK
          LocalParameters.leftU LocalParameters.leftL
        omega
      have e₃ : (LocalParameters.B c r).toNat=r-c := by
        unfold LocalParameters.B LocalParameters.rightR; omega
      have e₄ : (LocalParameters.D c r).toNat=4*c-3*r := by
        unfold LocalParameters.D LocalParameters.B LocalParameters.rightJ
          LocalParameters.rightR LocalParameters.rightV
        omega
      dsimp only
      rw [e₁,e₂,e₃,e₄,min_eq_left (show 3*r-5*b≤2*b-r by omega),
        min_eq_right (show 4*c-3*r≤r-c by omega),← Nat.sub_mul,
        show 2*b-r-(3*r-5*b)=7*b-4*r by omega]
      exact Hfit
    · exact H b c hb hs hc (by omega) (by omega) (by omega) (by omega) (lt_of_not_ge Hfit)

theorem original_iff :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 ↔
    MissingZero ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  rw [← zero_iff]
  constructor
  · intro H
    exact ⟨fun b c hb hs hc _ => H b c hb hs hc,fun b c hb hs hc _ => H b c hb hs hc⟩
  · rintro ⟨hz,hp⟩
    apply OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.main _ hz hp
    intro b c hb hs hc
    let r := expected b c
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    change (c=b+1 ∨ u/k≠v/j ∨ (u%k)*(j-v%j)≤r) → BoundedWitness b c r
    intro h
    by_cases he : c=b+1
    · subst c
      exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
    by_cases hq : u/k=v/j
    · exact DirectCapacity.equal_capacity b c hb (by omega) hc hq
        ((h.resolve_left he).resolve_left (not_not.mpr hq))
    · exact BinaryDetector.all_unequal b c hb (by omega) hc hq
#print axioms zero_iff
#print axioms original_iff
end ResearchVerification.Friedland.RectH2.FourierPoles
