import ResearchVerification.Friedland.SquareH2.SatelliteCrossProfiles
import ResearchVerification.Friedland.SquareH2.SatelliteJetProfiles
import ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout

/-! The exact finite witness interfaces needed for the restricted
square satellite construction. They are ordinary propositions supplied
as arguments, NOT axioms. No old finite witness data imports. -/
namespace ResearchVerification.Friedland.SquareH2.SatelliteRestrictedProviders

open Matrix SatelliteSquareLayout
open SatelliteJetTemplates SatelliteJetPrefixApplication

def CrossProof (k : Fin 22) : Prop :=
  let P := SatelliteCrossLibrary.profile k
  ∃ d : SatelliteCrossCertificates.Data P.b P.c P.r P.s P.e,
    SatelliteCrossCertificates.respects P.kr P.ks d ∧
      SatelliteCrossCertificates.FullBasis d

def CrossProvider : Prop := ∀ k : Fin 22,k.val < 7 → CrossProof k

def JetProof (P : SatelliteJetLibrary.Profile) : Prop :=
  ∃ d : Data P.h P.t P.j P.e P.f P.p,
    Respects d ∧ ∃ eps : ℂ,eps ≠ 0 ∧ ∀ l ≤ P.p,
      prefixCount P.h P.j P.e l P.baseRank P.fillRank ≤ (prefixMatrix d l eps).rank

def JointProvider : Prop :=
  ∀ a : Fin 4,a.val < 3 → ∀ j : Fin 3,
    JetProof (SatelliteJetLibrary.jointProfile a j 0)

def JetCrossProvider : Prop :=
  ∀ a : Fin 4,a.val < 3 → JetProof (SatelliteJetLibrary.crossProfile a)

/-- There are no unmarked nonempty macro blocks in a square layout. -/
theorem width_zero_of_marks_zero (L : Layout) (i : Block L)
    (hm : bm L i = 0) : bw L i = 0 := by
  by_cases h0 : i.val = 0
  · have ht : t L = 0 := by simpa only [bm,if_pos h0] using hm
    rcases anchor_shape L with H|H|H|H <;> omega
  · by_cases ho : isOrdinary L i
    · have H : (3 : ℕ)=0 := by simpa only [bm,if_neg h0,if_pos ho] using hm
      omega
    · by_cases hr : i=residualBlock L
      · have H : 3*L.residual.val=0 := by
          simpa only [bm,if_neg h0,if_neg ho,if_pos hr] using hm
        simp only [bw,if_neg h0,if_neg ho,if_pos hr]
        omega
      · have H : (9 : ℕ)=0 := by
          simpa only [bm,if_neg h0,if_neg ho,if_neg hr] using hm
        omega

/-- Every ordinary cross profile beyond the first seven has a
nonempty but unmarked right block. It cannot be selected in a
square layout. This works even without restricting the anchor. -/
theorem excluded_profile (k : Fin 22) (hk : 7 ≤ k.val) :
    (SatelliteCrossLibrary.profile k).s=0 ∧
      0 < (SatelliteCrossLibrary.profile k).c := by
  fin_cases k <;> norm_num at hk <;> decide +kernel

theorem profile_lt_seven (L : Layout) (i : Block L) (k : Fin 22)
    (hc : (SatelliteCrossLibrary.profile k).c=bw L i)
    (hs : (SatelliteCrossLibrary.profile k).s=bm L i) : k.val < 7 := by
  by_contra! hk
  obtain ⟨hz,hp⟩ := excluded_profile k hk
  have hm : bm L i=0 := hs.symm.trans hz
  have hw := width_zero_of_marks_zero L i hm
  rw [hc,hw] at hp
  omega

/-- No exceptional six-width anchor is necessary when the singleton
count is at least three. -/
theorem exists_singleton (m d : ℕ) (hd : 2*(m+d)+3 ≤ 3*m) :
    ∃ L : Layout,L.anchor.val < 3 ∧ width L=m ∧ marks L=m+d := by
  let v := m-2*d
  have hv : 3 ≤ v := by dsimp [v]; omega
  have hsum : v+2*d=m := by dsimp [v]; omega
  let a : Fin 4 := ⟨(v-3)%3,by omega⟩
  let k := (v-3)/3
  let l := d/3
  let j : Fin 3 := ⟨d%3,by omega⟩
  have ha : a.val < 3 := by dsimp [a]; omega
  let L : Layout := ⟨a,k,l,j,fun H => (by omega : False).elim⟩
  have hV : 3+a.val+3*k=v := by dsimp [a,k]; omega
  have hU : 3*l+j.val=d := by dsimp [l,j]; omega
  refine ⟨L,ha,?_,?_⟩
  · change 3+a.val+3*k+2*(3*l+j.val)=m
    omega
  · change (if a.val=3 then 8 else 3+a.val)+3*k+3*(3*l+j.val)=m+d
    rw [if_neg (by omega : a.val≠3)]
    omega

#print axioms profile_lt_seven
#print axioms exists_singleton
end ResearchVerification.Friedland.SquareH2.SatelliteRestrictedProviders
