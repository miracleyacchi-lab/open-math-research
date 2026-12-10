import ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting
import ResearchVerification.Friedland.SquareH2.SatelliteJetBlocks
import ResearchVerification.Friedland.SquareH2.SatelliteMicroCross

/-! Exhaustive list of allowed numerical tile types and the exact
local-rank consequence of each. The final missing enumeration is
purely arithmetic: prove that every sector of the explicit layout
has one of these types and the signed charges match its dimensions.
No local geometric rank premise is included in the certificate. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteSectorAccounting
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

/-- Every listed tile type has the required genuine local rank.
The input is only its actual numerical placement and allocated
probe prefix. No new geometric assumption. -/
theorem local_rank (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    {s : Sector L} {i j : Block L} {R D : ℕ} (hc : TileCase L s i j R D)
    (l : ℕ) (hl : l≤(D+2)/3) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=i ∧ b (ep p)=j) :
    ∃ w : Param L E → ℂ,R-D+min (3*l) D≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b) s).map (eval w)).rank := by
  classical
  cases hc with
  | empty s i j => exact ⟨fun _ => 0,by simp⟩
  | ordinary q =>
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.ordinary_tile L q E l a b ep hp (by omega)
    exact ⟨w,by omega⟩
  | forward i j hne k hb hc hr hs =>
    have hl' : l≤(profile k).e := by omega
    obtain ⟨w,hw⟩ := SatelliteCrossBlocks.from_blocks L E a b i j hne k l hl'
      hb hc hr hs ep hp
    have H := SatelliteCrossLibrary.profile_card k
    rw [← hb,← hc,← hr,← hs] at hw
    exact ⟨w,by omega⟩
  | reverse i j hne k hb hc hr hs =>
    have hl' : l≤(profile k).e := by omega
    obtain ⟨w,hw⟩ := SatelliteCrossBlocks.reverse_blocks L E a b i j hne k l hl'
      hb hc hr hs ep hp
    have H := SatelliteCrossLibrary.profile_card k
    rw [← hb,← hc,← hr,← hs] at hw
    exact ⟨w,by omega⟩
  | micro i j hne u v hwi hwj hmi hmj =>
    obtain ⟨w,hw⟩ := SatelliteMicroCross.macro_cross L E a b i j hne u v hwi hwj hmi hmj
    exact ⟨w,by simpa using hw⟩
  | full q =>
    have hl' : l≤(crossProfile L.anchor).p := by rwa [Profiles.cross_cap]
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.full_tile L q E l a b ep hp hl'
    change prefixCount (SatelliteJetLibrary.anchorWidth L.anchor) 3 0 l
      (crossProfile L.anchor).baseRank (crossProfile L.anchor).fillRank-
        3*(SatelliteJetLibrary.anchorWidth L.anchor)*(SatelliteJetLibrary.anchorWidth L.anchor)≤_ at hw
    rw [Profiles.cross_count] at hw
    exact ⟨w,hw⟩
  | joint =>
    have hl' : l≤(jointProfile L.anchor L.residual 0).p := by rwa [Profiles.joint_cap]
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.joint_tile L E l a b ep hp hl'
    change prefixCount (SatelliteJetLibrary.anchorWidth L.anchor) L.residual.val 0 l
      (jointProfile L.anchor L.residual 0).baseRank 0≤_ at hw
    rw [Profiles.joint_count] at hw
    exact ⟨w,hw⟩

/-- The sole remaining layout obligation is an arithmetic certificate
on the explicitly defined integer charges. It contains no rank,
matrix invertibility, genericity, factor existence or geometry. -/
structure BudgetPlan (L : Layout) where
  left : Sector L → Block L
  right : Sector L → Block L
  nonnegative : ∀ s,0≤deficitZ L s
  fit : ∀ s,deficits L s≤rows L s
  divisible : ∀ s : Sector L,s.val+1<sectorCount L → deficits L s%3=0
  classify : ∀ s,TileCase L s (left s) (right s) (rows L s) (deficits L s)

set_option maxHeartbeats 1500000 in
/-- Once the exact arithmetic classification is established, every
width and every external prefix has the original expected mixed rank.
The local ranks are supplied by the actual finite witnesses above. -/
theorem rank_of_plan (L : Layout) (P : BudgetPlan L) (E : ℕ) :
    ∃ (a b : Fin E → Block L) (w : Param L E → ℂ),
      min (3*(width L)^2) (marks L*(2*width L+1)+3*E)≤
        ((matrix L E a b).map (eval w)).rank := by
  classical
  let last := jet (blocks L) (blocks L-1)
  let R : Fin (last+1) → ℕ := rows L
  let D : Fin (last+1) → ℕ := deficits L
  let c := cap D
  let a := SatelliteProbeAllocation.source L c E (sectorCount L) P.left
  let b := SatelliteProbeAllocation.source L c E (sectorCount L) P.right
  have hdiv (i : Fin last) : D i.castSucc%3=0 := by
    apply P.divisible i.castSucc
    have hi := i.isLt
    change i.val+1<last+1
    omega
  have hlocal (s : Sector L) : ∃ w : Param L E → ℂ,
      need R D E s≤((tile (matrix L E a b) (rowHome L)
        (colHome L E a b) s).map (eval w)).rank := by
    let l := SatelliteProbeAllocation.count c E s.val
    have hl : l≤(deficits L s+2)/3 := by
      have H := SatelliteProbeAllocation.count_le c E s.val
      change l≤cap D s.val at H
      rw [cap_at] at H
      exact H
    obtain ⟨w,hw⟩ := local_rank L E a b (P.classify s) l hl
      (SatelliteProbeAllocation.embed c E s.val)
      (fun p => ⟨SatelliteProbeAllocation.source_embed L c E (sectorCount L) P.left s p,
        SatelliteProbeAllocation.source_embed L c E (sectorCount L) P.right s p⟩)
    exact ⟨w,hw⟩
  obtain ⟨w,hw⟩ := global_rank L E a b (need R D E) hlocal
  rw [sum_need R D E P.fit hdiv] at hw
  have hr : (∑ i,R i)=3*(width L)^2 := sum_rows L
  have hd : (∑ i,D i)+marks L*(2*width L+1)=3*(width L)^2 :=
    sum_deficits L P.nonnegative
  have hbase : (∑ i,R i)-(∑ i,D i)=marks L*(2*width L+1) := by omega
  rw [hbase,hr] at hw
  exact ⟨a,b,w,hw⟩

#print axioms local_rank
#print axioms rank_of_plan

end ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch
