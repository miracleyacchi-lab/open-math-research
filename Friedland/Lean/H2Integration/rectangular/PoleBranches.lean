import RectangularH2
import PositiveSplit
open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1
/- A single prescribed response covers the first range. The two
strict residuals require different Fourier lengths. -/
def H1 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ 0<u/k) →
    3*(u%k) < 4*(k-u%k) →
    let a:=u%k
    let g:=k-a
    let B:=v%j
    let l:=j-B
    a*l≤ min a g * min l B+r →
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
    let a:=u%k
    let g:=k-a
    let B:=v%j
    let l:=j-B
    (min a g * min l B+r<a*l ∧ a<g) →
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
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ 0<u/k) →
    3*(u%k) < 4*(k-u%k) →
    let a:=u%k
    let g:=k-a
    let B:=v%j
    let l:=j-B
    (min a g * min l B+r<a*l ∧ g≤a) →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro single low high b c hb hl hc r u k v j h g₀
  let a:=u%k
  let g:=k-a
  let B:=v%j
  let l:=j-B
  rcases le_or_gt (a*l) (min a g * min l B+r) with hs|hs
  · exact single b c hb hl hc h g₀ hs
  rcases lt_or_ge a g with h'|h'
  · exact low b c hb hl hc h g₀ ⟨hs,h'⟩
  · exact high b c hb hl hc h g₀ ⟨hs,h'⟩
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity
  FourierPoles Chain ActualGenericCompletion RegularRightChart
set_option maxHeartbeats 5500000
set_option maxRecDepth 7800


theorem single_pole_case : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro b c hb _ hc r u k R J h hg₀ a g B D branch
  obtain ⟨hs,he,_,hd⟩:=h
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
  have hq₀:r=3*((u/k+1)*a+u/k*g)+2*(a+g):=by dsimp [a,g];rw [hl',hl];exact hq
  have hp₀:r=3*((u/k+1)*B+u/k*D)+(B+D):=by dsimp [B,D];rw [he,ht',ht];exact hp
  have hb₀:b=2*((u/k+1)*a+u/k*g)+(a+g):=by dsimp [a,g];rw [hl',hl];exact hb'
  have hc₀:c=2*((u/k+1)*B+u/k*D)+(B+D):=by dsimp [B,D];rw [he,ht',ht];exact hc'
  exact partial_lift _ _ _ _ _ _ _ _ _ hq₀ hb₀ hp₀ hc₀ (singleton_chart _ _ _ _ _ _ hq₀ hp₀ branch)
#print axioms single_pole_case

theorem low_pole_case : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro b c hb _ hc r u k R J h hg₀ a g B D branch
  obtain ⟨hs,he,_,hd⟩:=h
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
  have hq₀:r=3*((u/k+1)*a+u/k*g)+2*(a+g):=by dsimp [a,g];rw [hl',hl];exact hq
  have hp₀:r=3*((u/k+1)*B+u/k*D)+(B+D):=by dsimp [B,D];rw [he,ht',ht];exact hp
  have hb₀:b=2*((u/k+1)*a+u/k*g)+(a+g):=by dsimp [a,g];rw [hl',hl];exact hb'
  have hc₀:c=2*((u/k+1)*B+u/k*D)+(B+D):=by dsimp [B,D];rw [he,ht',ht];exact hc'
  have cap:=common_budget _ _ _ _ _ b c r r hq₀ hb₀ hp₀ hc₀ hS
  have hg:0<g:=Nat.sub_pos_of_lt (Nat.mod_lt u hk)
  have hD:0<D:=Nat.sub_pos_of_lt (Nat.mod_lt R hJ)
  obtain ⟨h₁,h₂⟩:=branch
  have hr:ResponseRank (u/k) a g B D:=by
    rw [min_eq_left h₂.le] at h₁
    have hbD:B<D:=by
      by_contra! hh
      rw [min_eq_left hh] at h₁
      omega
    rw [min_eq_right hbD.le] at h₁
    have ha:0<a:=by
      by_contra! hu
      simp [show a=0 by omega] at h₁
    have hpB:0<B:=by
      by_contra! hu
      simp [show B=0 by omega] at cap
      omega
    exact low_response ha hpB h₂.le hbD.le
  apply moving_partial_lift _ _ _ _ _ _ _ _ _ hq₀ hb₀ hp₀ hc₀
  apply moving_of_loose
  obtain ⟨m,lam,M,hw,hL,hT,hz,z,hu,hmin⟩:=hr
  refine ⟨m,lam,M,fun v hv => all_shared_left hd r hq₀ hp₀ lam hL hT hz hw M v hv,z,hu,?_⟩
  omega
#print axioms low_pole_case

theorem high_pole_case : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro b c hb _ hc r u k R J h hg₀ a g B D branch
  obtain ⟨hs,he,_,hd⟩:=h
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
  have hq₀:r=3*((u/k+1)*a+u/k*g)+2*(a+g):=by dsimp [a,g];rw [hl',hl];exact hq
  have hp₀:r=3*((u/k+1)*B+u/k*D)+(B+D):=by dsimp [B,D];rw [he,ht',ht];exact hp
  have hb₀:b=2*((u/k+1)*a+u/k*g)+(a+g):=by dsimp [a,g];rw [hl',hl];exact hb'
  have hc₀:c=2*((u/k+1)*B+u/k*D)+(B+D):=by dsimp [B,D];rw [he,ht',ht];exact hc'
  have cap:=common_budget _ _ _ _ _ b c r r hq₀ hb₀ hp₀ hc₀ hS
  have hg:0<g:=Nat.sub_pos_of_lt (Nat.mod_lt u hk)
  have hD:0<D:=Nat.sub_pos_of_lt (Nat.mod_lt R hJ)
  obtain ⟨h₁,h₂⟩:=branch
  have hr:ResponseRank (u/k) a g B D:=by
    rw [min_eq_right h₂] at h₁
    have hDB:D≤B:=by
      by_contra! hh
      rw [min_eq_right hh.le] at h₁
      omega
    exact high_response hg hD h₂ hDB hg₀
  apply moving_partial_lift _ _ _ _ _ _ _ _ _ hq₀ hb₀ hp₀ hc₀
  apply moving_of_loose
  obtain ⟨m,lam,M,hw,hL,hT,hz,z,hu,hmin⟩:=hr
  refine ⟨m,lam,M,fun v hv => all_shared_left hd r hq₀ hp₀ lam hL hT hz hw M v hv,z,hu,?_⟩
  omega
#print axioms high_pole_case
end ResearchVerification.Friedland.RectH2.CommonFloor

#oma_guard reduction OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.main OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.H2 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.H3
#print axioms OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1.main
