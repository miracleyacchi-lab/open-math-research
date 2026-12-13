import ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedCrossCertificates
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedDirectJet

/-! The exact nineteen local providers are separated from the remaining
large unit checks. This module uses the scratch-only restricted assembly;
it is not intended to import the original unrestricted RawIntegration.
The twelve unit propositions below are genuine obligations, not axioms. -/
namespace ResearchVerification.Friedland.SquareH2.RestrictedProviderBridge

open Matrix SatelliteJetTemplates SatelliteJetPrefixApplication
open SatelliteRestrictedProviders RestrictedDirectJet
open scoped BigOperators

variable {h t j e f p : ℕ}

/-- Least external prefix in which the original column is retained. -/
def activation : Orig h t j e f p → ℕ
  | .inr (.inr (s,_)) => s.val+1
  | _ => 0

theorem keep_iff_activation (l : ℕ) (u : Orig h t j e f p) :
    keep l u=true ↔ activation u≤l := by
  rcases u with u|u|⟨s,i⟩
  · simp [keep,activation]
  · simp [keep,activation]
  · simp only [keep,activation,decide_eq_true_eq]
    omega

/-- A single linear bound for each selected column proves retention
in every prefix. No repeated evaluation of the factor arrays. -/
theorem keep_of_stage (B l : ℕ)
    (sel : Fin (n h j e) → Orig h t j e f p)
    (hstage : ∀ i,activation (sel i)≤(i.val+3-B)/3)
    (i : Fin (min (n h j e) (B+3*l))) :
    keep l (sel (Fin.castLE (Nat.min_le_left _ _) i))=true := by
  apply (keep_iff_activation _ _).mpr
  have H := hstage (Fin.castLE (Nat.min_le_left _ _) i)
  have hi := lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
  change activation (sel (Fin.castLE (Nat.min_le_left _ _) i))≤
    (i.val+3-B)/3 at H
  exact H.trans (by omega)

/-- All prefix ranks follow from one exact independent-column minor. -/
theorem prefixes_of_stage (d : Data h t j e f p)
    (sel : Fin (n h j e) → Orig h t j e f p) (B : ℕ)
    (hu : IsUnit ((directMinor d sel).map (Int.castRingHom ℂ)))
    (hs : ∀ i,activation (sel i)≤(i.val+3-B)/3) :
    ∀ l : ℕ,min (n h j e) (B+3*l)≤(prefixMatrix d l 1).rank := by
  intro l
  exact prefix_of_unit d sel hu _ l (Nat.min_le_left _ _)
    (keep_of_stage B l sel hs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_0 : ∀ i : Fin 27,
    activation (sel0 i)≤(i.val+3-21)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_0 : Respects data0 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_0
    (hu : IsUnit ((directMinor data0 sel0).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (0:Fin 4) (0:Fin 3) 0) := by
  refine ⟨data0,support_0,1,one_ne_zero,?_⟩
  intro l _hl
  change min 27 (21+3*l)≤(prefixMatrix data0 l 1).rank
  exact prefixes_of_stage data0 sel0 21 hu stage_0 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_1 : ∀ i : Fin 75,
    activation (sel1 i)≤(i.val+3-66)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_1 : Respects data1 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_1
    (hu : IsUnit ((directMinor data1 sel1).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (0:Fin 4) (1:Fin 3) 0) := by
  refine ⟨data1,support_1,1,one_ne_zero,?_⟩
  intro l _hl
  change min 75 (66+3*l)≤(prefixMatrix data1 l 1).rank
  exact prefixes_of_stage data1 sel1 66 hu stage_1 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_2 : ∀ i : Fin 147,
    activation (sel2 i)≤(i.val+3-135)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_2 : Respects data2 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_2
    (hu : IsUnit ((directMinor data2 sel2).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (0:Fin 4) (2:Fin 3) 0) := by
  refine ⟨data2,support_2,1,one_ne_zero,?_⟩
  intro l _hl
  change min 147 (135+3*l)≤(prefixMatrix data2 l 1).rank
  exact prefixes_of_stage data2 sel2 135 hu stage_2 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_3 : ∀ i : Fin 243,
    activation (sel3 i)≤(i.val+3-234)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_3 : Respects data3 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_3
    (hu : IsUnit ((directMinor data3 sel3).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.crossProfile (0:Fin 4)) := by
  refine ⟨data3,support_3,1,one_ne_zero,?_⟩
  intro l _hl
  change min 243 (234+3*l)≤(prefixMatrix data3 l 1).rank
  exact prefixes_of_stage data3 sel3 234 hu stage_3 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_4 : ∀ i : Fin 48,
    activation (sel4 i)≤(i.val+3-36)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_4 : Respects data4 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_4
    (hu : IsUnit ((directMinor data4 sel4).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (1:Fin 4) (0:Fin 3) 0) := by
  refine ⟨data4,support_4,1,one_ne_zero,?_⟩
  intro l _hl
  change min 48 (36+3*l)≤(prefixMatrix data4 l 1).rank
  exact prefixes_of_stage data4 sel4 36 hu stage_4 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_5 : ∀ i : Fin 108,
    activation (sel5 i)≤(i.val+3-91)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_5 : Respects data5 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_5
    (hu : IsUnit ((directMinor data5 sel5).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (1:Fin 4) (1:Fin 3) 0) := by
  refine ⟨data5,support_5,1,one_ne_zero,?_⟩
  intro l _hl
  change min 108 (91+3*l)≤(prefixMatrix data5 l 1).rank
  exact prefixes_of_stage data5 sel5 91 hu stage_5 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_6 : ∀ i : Fin 192,
    activation (sel6 i)≤(i.val+3-170)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_6 : Respects data6 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_6
    (hu : IsUnit ((directMinor data6 sel6).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (1:Fin 4) (2:Fin 3) 0) := by
  refine ⟨data6,support_6,1,one_ne_zero,?_⟩
  intro l _hl
  change min 192 (170+3*l)≤(prefixMatrix data6 l 1).rank
  exact prefixes_of_stage data6 sel6 170 hu stage_6 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_7 : ∀ i : Fin 300,
    activation (sel7 i)≤(i.val+3-285)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_7 : Respects data7 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_7
    (hu : IsUnit ((directMinor data7 sel7).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.crossProfile (1:Fin 4)) := by
  refine ⟨data7,support_7,1,one_ne_zero,?_⟩
  intro l _hl
  change min 300 (285+3*l)≤(prefixMatrix data7 l 1).rank
  exact prefixes_of_stage data7 sel7 285 hu stage_7 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_8 : ∀ i : Fin 75,
    activation (sel8 i)≤(i.val+3-55)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_8 : Respects data8 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_8
    (hu : IsUnit ((directMinor data8 sel8).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (2:Fin 4) (0:Fin 3) 0) := by
  refine ⟨data8,support_8,1,one_ne_zero,?_⟩
  intro l _hl
  change min 75 (55+3*l)≤(prefixMatrix data8 l 1).rank
  exact prefixes_of_stage data8 sel8 55 hu stage_8 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_9 : ∀ i : Fin 147,
    activation (sel9 i)≤(i.val+3-120)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_9 : Respects data9 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_9
    (hu : IsUnit ((directMinor data9 sel9).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (2:Fin 4) (1:Fin 3) 0) := by
  refine ⟨data9,support_9,1,one_ne_zero,?_⟩
  intro l _hl
  change min 147 (120+3*l)≤(prefixMatrix data9 l 1).rank
  exact prefixes_of_stage data9 sel9 120 hu stage_9 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_10 : ∀ i : Fin 243,
    activation (sel10 i)≤(i.val+3-209)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_10 : Respects data10 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_10
    (hu : IsUnit ((directMinor data10 sel10).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.jointProfile (2:Fin 4) (2:Fin 3) 0) := by
  refine ⟨data10,support_10,1,one_ne_zero,?_⟩
  intro l _hl
  change min 243 (209+3*l)≤(prefixMatrix data10 l 1).rank
  exact prefixes_of_stage data10 sel10 209 hu stage_10 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_11 : ∀ i : Fin 363,
    activation (sel11 i)≤(i.val+3-342)/3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem support_11 : Respects data11 := by
  unfold Respects markAllowed
  decide +kernel

theorem provider_11
    (hu : IsUnit ((directMinor data11 sel11).map (Int.castRingHom ℂ))) :
    JetProof (SatelliteJetLibrary.crossProfile (2:Fin 4)) := by
  refine ⟨data11,support_11,1,one_ne_zero,?_⟩
  intro l _hl
  change min 363 (342+3*l)≤(prefixMatrix data11 l 1).rank
  exact prefixes_of_stage data11 sel11 342 hu stage_11 l

/-- Only these twelve genuine integer-minor unit propositions
remain from the direct jet library. The other 28 original jet
profiles are not needed by the new square assembly. -/
def UnitObligations : Prop :=
  IsUnit ((directMinor data0 sel0).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data1 sel1).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data2 sel2).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data3 sel3).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data4 sel4).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data5 sel5).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data6 sel6).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data7 sel7).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data8 sel8).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data9 sel9).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data10 sel10).map (Int.castRingHom ℂ)) ∧
  IsUnit ((directMinor data11 sel11).map (Int.castRingHom ℂ))

theorem ordinary_provider : CrossProvider := by
  intro k hk
  let i : Fin 7 := ⟨k.val,hk⟩
  have he : Fin.castLE (by decide : 7≤22) i=k := Fin.ext rfl
  have H := RestrictedCrossCertificates.singleton_verified i
  rw [he] at H
  exact H

theorem jet_providers_of_units (hu : UnitObligations) :
    JointProvider ∧ JetCrossProvider := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := hu
  constructor
  · intro a ha j
    fin_cases a
    · fin_cases j
      · exact provider_0 h0
      · exact provider_1 h1
      · exact provider_2 h2
    · fin_cases j
      · exact provider_4 h4
      · exact provider_5 h5
      · exact provider_6 h6
    · fin_cases j
      · exact provider_8 h8
      · exact provider_9 h9
      · exact provider_10 h10
    · exact (Nat.lt_irrefl 3 ha).elim
  · intro a ha
    fin_cases a
    · exact provider_3 h3
    · exact provider_7 h7
    · exact provider_11 h11
    · exact (Nat.lt_irrefl 3 ha).elim

/-- From the checked seven ordinary certificates and the twelve
remaining exact unit propositions to the entire restricted raw theorem. -/
theorem raw_of_units (hu : UnitObligations) :
    SatelliteRawIntegration.RestrictedRaw := by
  obtain ⟨hj,hc⟩ := jet_providers_of_units hu
  exact SatelliteRawIntegration.raw_of_providers ordinary_provider hc hj

#print axioms keep_of_stage
#print axioms prefixes_of_stage
#print axioms jet_providers_of_units
#print axioms raw_of_units

end ResearchVerification.Friedland.SquareH2.RestrictedProviderBridge
