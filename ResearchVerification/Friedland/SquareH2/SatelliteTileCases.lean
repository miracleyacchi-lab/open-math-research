import ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting
import ResearchVerification.Friedland.SquareH2.SatelliteCrossProfiles

/-! Numerical tile types and exact profile counts. Kept independent
of the heavy finite rank certificates so the general arithmetic
classification can be checked without evaluating those certificates. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch

open SatelliteSquareLayout SatelliteSquareSupport SatelliteSectorAccounting
open SatelliteJetTemplates (n)
open SatelliteJetPrefixApplication (prefixCount)
open SatelliteJetLibrary (crossProfile jointProfile crossDeficit jointDeficit)
open scoped BigOperators Nat Classical

namespace Profiles

def crossRows (a : Fin 4) : ℕ :=
  n (SatelliteJetLibrary.anchorWidth a) 3 0-3*(SatelliteJetLibrary.anchorWidth a)^2

def jointRows (a : Fin 4) (j : Fin 3) : ℕ :=
  n (SatelliteJetLibrary.anchorWidth a) j.val 0

theorem cross_cap (a : Fin 4) : (crossProfile a).p=(crossDeficit a+2)/3 := by
  fin_cases a <;> rfl

theorem joint_cap (a : Fin 4) (j : Fin 3) :
    (jointProfile a j 0).p=(jointDeficit a j 0+2)/3 := by
  fin_cases a <;> fin_cases j <;> rfl

theorem cross_count (a : Fin 4) (l : ℕ) :
    prefixCount (SatelliteJetLibrary.anchorWidth a) 3 0 l
      (crossProfile a).baseRank (crossProfile a).fillRank-
        3*(SatelliteJetLibrary.anchorWidth a)*(SatelliteJetLibrary.anchorWidth a)=
      crossRows a-crossDeficit a+min (3*l) (crossDeficit a) := by
  fin_cases a <;> norm_num [crossRows,crossDeficit,crossProfile,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetLibrary.anchorCorank,
    prefixCount,SatelliteJetTemplates.n,SatelliteJetTemplates.b,SatelliteJetTemplates.c] <;> omega

theorem joint_count (a : Fin 4) (j : Fin 3) (l : ℕ) :
    prefixCount (SatelliteJetLibrary.anchorWidth a) j.val 0 l
      (jointProfile a j 0).baseRank 0=
      jointRows a j-jointDeficit a j 0+min (3*l) (jointDeficit a j 0) := by
  fin_cases a <;> fin_cases j <;> norm_num [jointRows,jointDeficit,jointProfile,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetLibrary.anchorCorank,
    prefixCount,SatelliteJetTemplates.n,SatelliteJetTemplates.b,SatelliteJetTemplates.c] <;> omega

end Profiles

open SatelliteCrossLibrary (profile)

/-- All local cases in the square specialization of the retained
paper. The indices are the actual global home, the two probe-source
blocks, row dimension and grouped expected deficit. Empty numerical
sector indices carry no demand and no probe. -/
inductive TileCase (L : Layout) :
    Sector L → Block L → Block L → ℕ → ℕ → Prop
  | empty (s : Sector L) (i j : Block L) : TileCase L s i j 0 0
  | ordinary (q : Fin L.ordinary) :
      TileCase L (sector L (ordinaryBlock L q) (ordinaryBlock L q))
        (ordinaryBlock L q) (ordinaryBlock L q) 27 6
  | forward (i j : Block L) (hne : i≠j) (k : Fin 22)
      (hb : (profile k).b=bw L i) (hc : (profile k).c=bw L j)
      (hr : (profile k).r=bm L i) (hs : (profile k).s=bm L j) :
      TileCase L (sector L i j) i j (3*((profile k).b*(profile k).c)) (3*(profile k).e)
  | reverse (i j : Block L) (hne : i≠j) (k : Fin 22)
      (hb : (profile k).c=bw L i) (hc : (profile k).b=bw L j)
      (hr : (profile k).s=bm L i) (hs : (profile k).r=bm L j) :
      TileCase L (sector L i j) i j (3*((profile k).b*(profile k).c)) (3*(profile k).e)
  | micro (i j : Block L) (hne : i≠j) (u v : ℕ)
      (hwi : bw L i=2*u) (hwj : bw L j=2*v)
      (hmi : bm L i=3*u) (hmj : bm L j=3*v) :
      TileCase L (sector L i j) i j (12*u*v) 0
  | full (q : Fin L.full) :
      TileCase L (sector L (fullBlock L q) (fullBlock L q))
        (fullBlock L q) (fullBlock L q)
        (Profiles.crossRows L.anchor) (crossDeficit L.anchor)
  | joint :
      TileCase L (sector L (residualBlock L) (residualBlock L))
        (residualBlock L) (residualBlock L)
        (Profiles.jointRows L.anchor L.residual) (jointDeficit L.anchor L.residual 0)

/-- The sole remaining layout obligation is an arithmetic certificate
on the explicitly defined integer charges. It contains no rank,
matrix invertibility, genericity, factor existence or geometry. -/
structure BudgetPlan (L : Layout) where
  left : Sector L → Block L
  right : Sector L → Block L
  nonnegative : ∀ s,0 ≤ deficitZ L s
  fit : ∀ s,deficits L s ≤ rows L s
  divisible : ∀ s : Sector L,s.val+1 < sectorCount L → deficits L s%3=0
  classify : ∀ s,TileCase L s (left s) (right s) (rows L s) (deficits L s)


end ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch
