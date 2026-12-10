import ResearchVerification.Friedland.SatelliteJetDataTile000
import ResearchVerification.Friedland.SatelliteJetDataTile001
import ResearchVerification.Friedland.SatelliteJetDataTile002
import ResearchVerification.Friedland.SatelliteJetDataPilot
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile004Packed
import ResearchVerification.Friedland.SatelliteJetDataTile005
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile006Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile007Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile008Compact
import ResearchVerification.Friedland.SatelliteJetDataTile009
import ResearchVerification.Friedland.SatelliteJetDataTile010
import ResearchVerification.Friedland.SatelliteJetDataTile011
import ResearchVerification.Friedland.SatelliteJetDataTile012
import ResearchVerification.Friedland.SatelliteJetDataTile013
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile014Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile015Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile016Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile017Compact
import ResearchVerification.Friedland.SatelliteJetDataTile018
import ResearchVerification.Friedland.SatelliteJetDataTile019
import ResearchVerification.Friedland.SatelliteJetDataTile020
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile021Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile022Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile023Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile024Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile025Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile026Compact
import ResearchVerification.Friedland.SatelliteJetDataTile027
import ResearchVerification.Friedland.SatelliteJetDataTile028
import ResearchVerification.Friedland.SatelliteJetDataTile029
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile030Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile031Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile032Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile033Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile034Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile035Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile036Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile037Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile038Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile039Compact
import ResearchVerification.Friedland.SatelliteJetPrefixApplication

/-! Complete finite index interface for the forty fixed jet templates
in the original uniform overmarked proof. Each case uses its actual
certificate, not an independent choice of factors for each prefix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteJetLibrary

open SatelliteJetTemplates SatelliteJetPrefixApplication

structure Profile where
  h : ℕ
  t : ℕ
  j : ℕ
  e : ℕ
  f : ℕ
  p : ℕ
  baseRank : ℕ
  fillRank : ℕ

def profile (i : Fin 40) : Profile :=
  (![
    (⟨3,3,0,0,0,2,21,0⟩ : Profile),
    (⟨3,3,0,1,0,4,24,0⟩ : Profile),
    (⟨3,3,0,2,0,6,27,0⟩ : Profile),
    (⟨3,3,1,0,0,3,63,0⟩ : Profile),
    (⟨3,3,1,1,0,6,69,0⟩ : Profile),
    (⟨3,3,1,2,0,9,75,0⟩ : Profile),
    (⟨3,3,2,0,0,4,129,0⟩ : Profile),
    (⟨3,3,2,1,0,8,138,0⟩ : Profile),
    (⟨3,3,2,2,0,12,147,0⟩ : Profile),
    (⟨4,4,0,0,0,4,36,0⟩ : Profile),
    (⟨4,4,0,1,0,7,40,0⟩ : Profile),
    (⟨4,4,0,2,0,10,44,0⟩ : Profile),
    (⟨4,4,1,0,0,6,88,0⟩ : Profile),
    (⟨4,4,1,1,0,10,95,0⟩ : Profile),
    (⟨4,4,1,2,0,13,102,0⟩ : Profile),
    (⟨4,4,2,0,0,8,164,0⟩ : Profile),
    (⟨4,4,2,1,0,12,174,0⟩ : Profile),
    (⟨4,4,2,2,0,17,184,0⟩ : Profile),
    (⟨5,5,0,0,0,7,55,0⟩ : Profile),
    (⟨5,5,0,1,0,10,60,0⟩ : Profile),
    (⟨5,5,0,2,0,14,65,0⟩ : Profile),
    (⟨5,5,1,0,0,9,117,0⟩ : Profile),
    (⟨5,5,1,1,0,14,125,0⟩ : Profile),
    (⟨5,5,1,2,0,18,133,0⟩ : Profile),
    (⟨5,5,2,0,0,12,203,0⟩ : Profile),
    (⟨5,5,2,1,0,17,214,0⟩ : Profile),
    (⟨5,5,2,2,0,22,225,0⟩ : Profile),
    (⟨6,8,0,0,0,2,104,0⟩ : Profile),
    (⟨6,8,0,1,0,5,112,0⟩ : Profile),
    (⟨6,8,0,2,0,8,120,0⟩ : Profile),
    (⟨6,8,1,0,0,2,184,0⟩ : Profile),
    (⟨6,8,1,1,0,6,195,0⟩ : Profile),
    (⟨6,8,1,2,0,11,206,0⟩ : Profile),
    (⟨6,8,2,0,0,2,288,0⟩ : Profile),
    (⟨6,8,2,1,0,8,302,0⟩ : Profile),
    (⟨6,8,2,2,0,13,316,0⟩ : Profile),
    (⟨3,3,3,0,27,3,219,6⟩ : Profile),
    (⟨4,4,3,0,48,5,264,12⟩ : Profile),
    (⟨5,5,3,0,75,7,313,20⟩ : Profile),
    (⟨6,8,3,0,108,1,416,4⟩ : Profile)
  ] : Fin 40 → Profile) i

/-- Closed lookup of all forty original finite statements. -/
theorem verified (i : Fin 40) :
    ∃ d : Data (profile i).h (profile i).t (profile i).j
      (profile i).e (profile i).f (profile i).p,
    ∃ sel : Fin (n (profile i).h (profile i).j (profile i).e) →
      Aug (profile i).h (profile i).t (profile i).j
        (profile i).e (profile i).f (profile i).p,
      Verified d sel (profile i).baseRank (profile i).fillRank := by
  fin_cases i
  · exact SatelliteJetTemplates.Tile0.verified
  · exact SatelliteJetTemplates.Tile1.verified
  · exact SatelliteJetTemplates.Tile2.verified
  · exact SatelliteJetTemplates.Tile3.verified
  · exact SatelliteJetTemplates.Tile4.verified
  · exact SatelliteJetTemplates.Tile5.verified
  · exact SatelliteJetTemplates.Tile6.verified
  · exact SatelliteJetTemplates.Tile7.verified
  · exact SatelliteJetTemplates.Tile8.verified
  · exact SatelliteJetTemplates.Tile9.verified
  · exact SatelliteJetTemplates.Tile10.verified
  · exact SatelliteJetTemplates.Tile11.verified
  · exact SatelliteJetTemplates.Tile12.verified
  · exact SatelliteJetTemplates.Tile13.verified
  · exact SatelliteJetTemplates.Tile14.verified
  · exact SatelliteJetTemplates.Tile15.verified
  · exact SatelliteJetTemplates.Tile16.verified
  · exact SatelliteJetTemplates.Tile17.verified
  · exact SatelliteJetTemplates.Tile18.verified
  · exact SatelliteJetTemplates.Tile19.verified
  · exact SatelliteJetTemplates.Tile20.verified
  · exact SatelliteJetTemplates.Tile21.verified
  · exact SatelliteJetTemplates.Tile22.verified
  · exact SatelliteJetTemplates.Tile23.verified
  · exact SatelliteJetTemplates.Tile24.verified
  · exact SatelliteJetTemplates.Tile25.verified
  · exact SatelliteJetTemplates.Tile26.verified
  · exact SatelliteJetTemplates.Tile27.verified
  · exact SatelliteJetTemplates.Tile28.verified
  · exact SatelliteJetTemplates.Tile29.verified
  · exact SatelliteJetTemplates.Tile30.verified
  · exact SatelliteJetTemplates.Tile31.verified
  · exact SatelliteJetTemplates.Tile32.verified
  · exact SatelliteJetTemplates.Tile33.verified
  · exact SatelliteJetTemplates.Tile34.verified
  · exact SatelliteJetTemplates.Tile35.verified
  · exact SatelliteJetTemplates.Tile36.verified
  · exact SatelliteJetTemplates.Tile37.verified
  · exact SatelliteJetTemplates.Tile38.verified
  · exact SatelliteJetTemplates.Tile39.verified

/-- One actual nonzero perturbation works for all prefixes of a
selected finite profile. -/
theorem all_prefixes (i : Fin 40) :
    ∃ d : Data (profile i).h (profile i).t (profile i).j
      (profile i).e (profile i).f (profile i).p,
      Respects d ∧ ∃ eps : ℂ,eps ≠ 0 ∧ ∀ l ≤ (profile i).p,
        prefixCount (profile i).h (profile i).j (profile i).e l
          (profile i).baseRank (profile i).fillRank ≤ (prefixMatrix d l eps).rank := by
  obtain ⟨d,sel,hc⟩ := verified i
  obtain ⟨eps,he,hp⟩ := simultaneous_prefixes d sel
    (profile i).baseRank (profile i).fillRank hc
  exact ⟨d,hc.support,eps,he,hp⟩

/-- The original 36 joint profiles, indexed by the anchor family,
residual satellite count and residual unmarked column count. -/
def jointIndex (a : Fin 4) (j e : Fin 3) : Fin 40 :=
  ⟨9*a.val+3*j.val+e.val,by omega⟩

def crossIndex (a : Fin 4) : Fin 40 := ⟨36+a.val,by omega⟩

def anchorWidth (a : Fin 4) : ℕ := 3+a.val

def anchorMarks (a : Fin 4) : ℕ :=
  if a.val=3 then 8 else anchorWidth a

def anchorExcess (a : Fin 4) : ℕ := 3*anchorWidth a-2*anchorMarks a

def anchorCorank (a : Fin 4) : ℕ :=
  3*(anchorWidth a)^2-anchorMarks a*(2*anchorWidth a+1)

def jointDeficit (a : Fin 4) (j e : Fin 3) : ℕ :=
  anchorCorank a+j.val*(2*anchorExcess a-3)+
    e.val*(3*anchorWidth a-anchorMarks a+3*j.val)

def crossDeficit (a : Fin 4) : ℕ := 3*(2*anchorExcess a-3)

def jointProfile (a : Fin 4) (j e : Fin 3) : Profile :=
  let h := anchorWidth a
  let t := anchorMarks a
  let D := jointDeficit a j e
  ⟨h,t,j.val,e.val,0,(D+2)/3,n h j.val e.val-D-3*j.val,0⟩

def crossProfile (a : Fin 4) : Profile :=
  let h := anchorWidth a
  let t := anchorMarks a
  let D := crossDeficit a
  ⟨h,t,3,0,3*h*h,(D+2)/3,n h 3 0-D-9-anchorCorank a,anchorCorank a⟩

/-- The concrete table and the symbolic profile formulas in the
existing overmark proof match exactly. -/
theorem joint_profile_eq (a : Fin 4) (j e : Fin 3) :
    profile (jointIndex a j e)=jointProfile a j e := by
  fin_cases a <;> fin_cases j <;> fin_cases e <;> rfl

theorem cross_profile_eq (a : Fin 4) :
    profile (crossIndex a)=crossProfile a := by
  fin_cases a <;> rfl

/-- The complete table interface for the 36 residual joint cases. -/
theorem joint_verified (a : Fin 4) (j e : Fin 3) :
    ∃ d : Data (jointProfile a j e).h (jointProfile a j e).t
      (jointProfile a j e).j (jointProfile a j e).e
      (jointProfile a j e).f (jointProfile a j e).p,
    ∃ sel : Fin (n (jointProfile a j e).h (jointProfile a j e).j
      (jointProfile a j e).e) →
      Aug (jointProfile a j e).h (jointProfile a j e).t
        (jointProfile a j e).j (jointProfile a j e).e
        (jointProfile a j e).f (jointProfile a j e).p,
      Verified d sel (jointProfile a j e).baseRank (jointProfile a j e).fillRank := by
  have H := verified (jointIndex a j e)
  rwa [joint_profile_eq] at H

/-- The remaining four whole three-satellite cross profiles. -/
theorem cross_verified (a : Fin 4) :
    ∃ d : Data (crossProfile a).h (crossProfile a).t
      (crossProfile a).j (crossProfile a).e (crossProfile a).f (crossProfile a).p,
    ∃ sel : Fin (n (crossProfile a).h (crossProfile a).j (crossProfile a).e) →
      Aug (crossProfile a).h (crossProfile a).t (crossProfile a).j
        (crossProfile a).e (crossProfile a).f (crossProfile a).p,
      Verified d sel (crossProfile a).baseRank (crossProfile a).fillRank := by
  have H := verified (crossIndex a)
  rwa [cross_profile_eq] at H

/-- The exact prefix lower bound for a joint profile is the row
count minus its residual deficit, plus the first l radial arms. -/
theorem joint_prefix_count (a : Fin 4) (j e : Fin 3) (l : ℕ) :
    prefixCount (jointProfile a j e).h (jointProfile a j e).j
      (jointProfile a j e).e l (jointProfile a j e).baseRank
        (jointProfile a j e).fillRank =
    min (n (anchorWidth a) j.val e.val)
      (n (anchorWidth a) j.val e.val-jointDeficit a j e+3*l) := by
  fin_cases a <;> fin_cases j <;> fin_cases e <;> rfl

theorem cross_prefix_count (a : Fin 4) (l : ℕ) :
    prefixCount (crossProfile a).h (crossProfile a).j (crossProfile a).e l
      (crossProfile a).baseRank (crossProfile a).fillRank =
    min (n (anchorWidth a) 3 0)
      (n (anchorWidth a) 3 0-crossDeficit a+3*l) := by
  fin_cases a <;> rfl

#print axioms joint_prefix_count
#print axioms cross_prefix_count
#print axioms joint_verified
#print axioms cross_verified

#print axioms verified
#print axioms all_prefixes

end ResearchVerification.Friedland.SquareH2.SatelliteJetLibrary
