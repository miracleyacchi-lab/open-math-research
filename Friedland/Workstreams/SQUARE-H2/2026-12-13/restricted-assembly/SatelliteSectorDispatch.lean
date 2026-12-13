import ResearchVerification.Friedland.SquareH2.SatelliteTileCases
import ResearchVerification.Friedland.SquareH2.SatelliteJetBlocks
import ResearchVerification.Friedland.SquareH2.SatelliteMicroCross

/-! Exhaustive list of allowed numerical tile types and the exact
local-rank consequence of each. The final missing enumeration is
purely arithmetic: prove that every sector of the explicit layout
has one of these types and the signed charges match its dimensions.
No local geometric rank premise is included in the certificate. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteSectorAccounting
open SatelliteJetTemplates (n)
open SatelliteJetPrefixApplication (prefixCount)
open SatelliteJetLibrary (crossProfile jointProfile crossDeficit jointDeficit)
open scoped BigOperators Nat Classical

open SatelliteCrossLibrary (profile)

/-- Every listed tile type has the required genuine local rank.
The input is only its actual numerical placement and allocated
probe prefix. No new geometric assumption. -/
theorem local_rank (hCross : CrossProvider) (hJet : JetCrossProvider)
    (hJoint : JointProvider) (L : Layout) (ha : L.anchor.val < 3) (E : ℕ) (a b : Fin E → Block L)
    {s : Sector L} {i j : Block L} {R D : ℕ} (hc : TileCase L s i j R D)
    (l : ℕ) (hl : l ≤(D+2)/3) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=i ∧ b (ep p)=j) :
    ∃ w : Param L E → ℂ,R-D+min (3*l) D ≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b) s).map (eval w)).rank := by
  classical
  cases hc with
  | empty s i j => exact ⟨fun _ => 0,by simp⟩
  | ordinary q =>
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.ordinary_tile hJoint L q E l a b ep hp (by omega)
    exact ⟨w,by omega⟩
  | forward i j hne k hb hc hr hs =>
    have hl' : l ≤(profile k).e := by omega
    obtain ⟨w,hw⟩ := SatelliteCrossBlocks.from_blocks hCross L E a b i j hne k l hl'
      hb hc hr hs ep hp
    have H := SatelliteCrossLibrary.profile_card k
    rw [Nat.mul_assoc 3 (profile k).b (profile k).c] at H
    rw [← hb,← hc,← hr,← hs] at hw
    exact ⟨w,by omega⟩
  | reverse i j hne k hb hc hr hs =>
    have hl' : l ≤(profile k).e := by omega
    obtain ⟨w,hw⟩ := SatelliteCrossBlocks.reverse_blocks hCross L E a b i j hne k l hl'
      hb hc hr hs ep hp
    have H := SatelliteCrossLibrary.profile_card k
    rw [Nat.mul_assoc 3 (profile k).b (profile k).c] at H
    rw [← hb,← hc,← hr,← hs] at hw
    exact ⟨w,by omega⟩
  | micro i j hne u v hwi hwj hmi hmj =>
    obtain ⟨w,hw⟩ := SatelliteMicroCross.macro_cross hCross L E a b i j hne u v hwi hwj hmi hmj
    exact ⟨w,by simpa using hw⟩
  | full q =>
    have hl' : l ≤(crossProfile L.anchor).p := by rwa [Profiles.cross_cap]
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.full_tile hJet L ha q E l a b ep hp hl'
    change prefixCount (SatelliteJetLibrary.anchorWidth L.anchor) 3 0 l
      (crossProfile L.anchor).baseRank (crossProfile L.anchor).fillRank-
        3*(SatelliteJetLibrary.anchorWidth L.anchor)*(SatelliteJetLibrary.anchorWidth L.anchor) ≤_ at hw
    rw [Profiles.cross_count] at hw
    exact ⟨w,hw⟩
  | joint =>
    have hl' : l ≤(jointProfile L.anchor L.residual 0).p := by rwa [Profiles.joint_cap]
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.joint_tile hJoint L ha E l a b ep hp hl'
    change prefixCount (SatelliteJetLibrary.anchorWidth L.anchor) L.residual.val 0 l
      (jointProfile L.anchor L.residual 0).baseRank 0 ≤_ at hw
    rw [Profiles.joint_count] at hw
    exact ⟨w,hw⟩

set_option maxHeartbeats 1500000 in
/-- Once the exact arithmetic classification is established, every
width and every external prefix has the original expected mixed rank.
The local ranks are supplied by the actual finite witnesses above. -/
theorem rank_of_plan (hCross : CrossProvider) (hJet : JetCrossProvider)
    (hJoint : JointProvider) (L : Layout) (ha : L.anchor.val < 3) (P : BudgetPlan L) (E : ℕ) :
    ∃ (a b : Fin E → Block L) (w : Param L E → ℂ),
      min (3*(width L)^2) (marks L*(2*width L+1)+3*E) ≤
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
    change i.val+1 < last+1
    omega
  have hlocal (s : Sector L) : ∃ w : Param L E → ℂ,
      need R D E s ≤((tile (matrix L E a b) (rowHome L)
        (colHome L E a b) s).map (eval w)).rank := by
    let l := SatelliteProbeAllocation.count c E s.val
    have hl : l ≤(deficits L s+2)/3 := by
      have H := SatelliteProbeAllocation.count_le c E s.val
      change l ≤ cap D s.val at H
      exact H.trans_eq (cap_at D s)
    obtain ⟨w,hw⟩ := local_rank hCross hJet hJoint L ha E a b (P.classify s) l hl
      (SatelliteProbeAllocation.embed c E s.val)
      (fun p => ⟨SatelliteProbeAllocation.source_embed L c E (sectorCount L) P.left s p,
        SatelliteProbeAllocation.source_embed L c E (sectorCount L) P.right s p⟩)
    exact ⟨w,hw⟩
  obtain ⟨w,hw⟩ := global_rank L E a b (need R D E) hlocal
  change (∑ i : Fin (last+1), need R D E i) ≤ ((matrix L E a b).map (eval w)).rank at hw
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
