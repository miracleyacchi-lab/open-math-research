import ProjectiveRecordCommon141
import ProjectiveTangentOpen141
import ProjectiveStackLabelSwap141

/-! Join record, radial, two-arm and genuine-dependence rank witnesses
with the same actual support and marker maxima. This is the exact
polynomial-open stage of CONTACT_FLAG on a common selected record. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem actual_common_record_contact_rank_gates141
    (d r L : ℕ) (hRank : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (P : MarkedState141 K I A B C → Prop) (hP : PolyOpenTest141 P)
    (b : MarkedState141 K I A B C) (hb : b.good d) (hPb : P b)
    (hRad : ∃ s : MarkedState141 K I A B C, s.good d ∧ r≤(radialReadout141 s).rank)
    (hAug : ∀ i : I, ∃ s : MarkedState141 K I A B C, s.good d ∧
      r+L≤(augmentedPairMatrix141 s i).rank)
    (hStack : ∃ i : I, ∃ s : MarkedState141 K I A B C, s.good d ∧
      d+r+1≤(actualStackMatrix141 s i).rank) :
    ∃ a : MarkedState141 K I A B C, a.good d ∧ P a ∧ r≤(radialReadout141 a).rank ∧
      (∀ i : I, r+L≤(augmentedPairMatrix141 a i).rank ∧ d+r+1≤(actualStackMatrix141 a i).rank) ∧
      (∀ s : MarkedState141 K I A B C, s.good d →
        (conormalMatrix139 s.f).rank ≤ (conormalMatrix139 a.f).rank) ∧
      ∀ i : I, ∀ s : MarkedState141 K I A B C, s.good d →
        (markerTest140 (s.x i) (s.y i)*conormalMatrix139 s.f).rank ≤
        (markerTest140 (a.x i) (a.y i)*conormalMatrix139 a.f).rank := by
  classical
  let S := MarkedState141 K I A B C
  obtain ⟨i,u,hu,huStack⟩ := hStack
  have hStackAll := actual_each_label_stack_witness141 d (d+r+1) u hu i huStack
  let Q : Unit ⊕ (I ⊕ I) → S → Prop := Sum.elim (fun _ s => r≤(radialReadout141 s).rank)
    (Sum.elim (fun i s => r+L≤(augmentedPairMatrix141 s i).rank)
      (fun i s => d+r+1≤(actualStackMatrix141 s i).rank))
  have hQ (j : Unit ⊕ (I ⊕ I)) : PolyOpenTest141 (Q j) := by
    rcases j with q | (i|i)
    · exact actual_radial_rank_open141 r
    · exact actual_augmented_pair_rank_open141 i (r+L)
    · exact actual_stack_rank_open141 i (d+r+1)
  have wQ (j : Unit ⊕ (I ⊕ I)) : ∃ s : S, s.good d ∧ Q j s := by
    rcases j with q | (i|i)
    · exact hRad
    · exact hAug i
    · exact hStackAll i
  obtain ⟨c,hc,hQc⟩ := actual_max_rank_open_join_finset141 Finset.univ Q d hRank b hb
    (fun j _ => hQ j) (fun j _ => wQ j)
  let Z : S → Prop := fun s => ∀ j ∈ Finset.univ, Q j s
  have hZ : PolyOpenTest141 Z := polyOpen_forall_finset141 _ Q (fun j _ => hQ j)
  obtain ⟨a,ha,hPa,hZa⟩ := actual_max_rank_open_join141 d hRank P Z hP hZ b c hb hc hPb hQc
  obtain ⟨w,hw,⟨hPw,hZw⟩,hp,hm⟩ := actual_support_marker_simultaneous_maxima141
    (fun s => P s ∧ Z s) (polyOpen_and141 P Z hP hZ) d hRank a ha ⟨hPa,hZa⟩
  exact ⟨w,hw,hPw,hZw (.inl ()) (Finset.mem_univ _),
    (fun i => ⟨hZw (.inr (.inl i)) (Finset.mem_univ _),
      hZw (.inr (.inr i)) (Finset.mem_univ _)⟩),hp,hm⟩

#print axioms actual_common_record_contact_rank_gates141
end
end RectangularH3.Projective
