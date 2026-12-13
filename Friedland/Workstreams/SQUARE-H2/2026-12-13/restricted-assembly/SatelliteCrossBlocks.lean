import ResearchVerification.Friedland.SquareH2.SatelliteCrossEmbedding
import ResearchVerification.Friedland.SquareH2.SatelliteProbeAllocation
import ResearchVerification.Friedland.SquareH2.SatelliteCrossOrientation

/-! Concrete macro-block instantiation of the ordinary cross
certificate transport. Exact block widths and own counts select the
finite profile; the probe interval is the actual disjoint allocation. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossBlocks

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteCrossLibrary
open scoped BigOperators Classical

def castEmbed (a b : ℕ) (h : a=b) : Fin a ↪ Fin b :=
  (finCongr h).toEmbedding

theorem from_blocks (hCross : CrossProvider) (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (i j : Block L) (hij : i≠j) (k : Fin 22) (l : ℕ)
    (hl : l≤(profile k).e)
    (hb : (profile k).b=bw L i) (hc : (profile k).c=bw L j)
    (hr : (profile k).r=bm L i) (hs : (profile k).s=bm L j)
    (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=i ∧ b (ep p)=j) :
    ∃ w : Param L E → ℂ,
      (bm L i)*(bw L j)+(bm L j)*(bw L i)+3*l≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L i j)).map (eval w)).rank := by
  let ey := (castEmbed _ _ hb).trans (coordEmbed L i)
  let ez := (castEmbed _ _ hc).trans (coordEmbed L j)
  let er := (castEmbed _ _ hr).trans (markEmbed L i)
  let es := (castEmbed _ _ hs).trans (markEmbed L j)
  obtain ⟨w,hw⟩ := SatelliteCrossEmbedding.from_library hCross L a b i j hij k (profile_lt_seven L j k hc hs) l hl
    ey ez er es ep
    (fun p => coord_owner L i (castEmbed _ _ hb p))
    (fun p => coord_owner L j (castEmbed _ _ hc p))
    (fun p => mark_owner L i (castEmbed _ _ hr p))
    (fun p => mark_owner L j (castEmbed _ _ hs p)) hp
  exact ⟨w,by simpa only [hb,hc,hr,hs] using hw⟩

/-- Connect a selected ordinary cross profile to its interval of the
actual probe allocation, with no additional choice of global labels. -/
theorem allocated_cross (hCross : CrossProvider) (L : Layout) (E n : ℕ) (cap : ℕ → ℕ)
    (left right : Fin n → Block L) (z : Fin n)
    (hne : left z≠right z) (k : Fin 22)
    (hcap : cap z.val≤(profile k).e)
    (hb : (profile k).b=bw L (left z))
    (hc : (profile k).c=bw L (right z))
    (hr : (profile k).r=bm L (left z))
    (hs : (profile k).s=bm L (right z)) :
    let a := SatelliteProbeAllocation.source L cap E n left
    let b := SatelliteProbeAllocation.source L cap E n right
    ∃ w : Param L E → ℂ,
      bm L (left z)*bw L (right z)+bm L (right z)*bw L (left z)+
        3*SatelliteProbeAllocation.count cap E z.val≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L (left z) (right z))).map (eval w)).rank := by
  dsimp only
  exact from_blocks hCross L E _ _ (left z) (right z) hne k _
    ((SatelliteProbeAllocation.count_le cap E z.val).trans hcap)
    hb hc hr hs (SatelliteProbeAllocation.embed cap E z.val)
    (fun p => ⟨SatelliteProbeAllocation.source_embed L cap E n left z p,
      SatelliteProbeAllocation.source_embed L cap E n right z p⟩)

/-- The reverse orientation of an existing cross profile uses
exactly the same finite witness after exchanging its long factors. -/
theorem reverse_blocks (hCross : CrossProvider) (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (i j : Block L) (hij : i≠j) (k : Fin 22) (l : ℕ)
    (hl : l≤(profile k).e)
    (hb : (profile k).c=bw L i) (hc : (profile k).b=bw L j)
    (hr : (profile k).s=bm L i) (hs : (profile k).r=bm L j)
    (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=i ∧ b (ep p)=j) :
    ∃ w : Param L E → ℂ,
      bm L i*bw L j+bm L j*bw L i+3*l≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L i j)).map (eval w)).rank := by
  obtain ⟨D,_,hD⟩ := hCross k (profile_lt_seven L i k hb hr)
  let ey := (castEmbed _ _ hb).trans (coordEmbed L i)
  let ez := (castEmbed _ _ hc).trans (coordEmbed L j)
  let er := (castEmbed _ _ hr).trans (markEmbed L i)
  let es := (castEmbed _ _ hs).trans (markEmbed L j)
  obtain ⟨w,hw⟩ := SatelliteCrossEmbedding.embed L a b i j hij
    ey ez er es ep
    (fun p => coord_owner L i (castEmbed _ _ hb p))
    (fun p => coord_owner L j (castEmbed _ _ hc p))
    (fun p => mark_owner L i (castEmbed _ _ hr p))
    (fun p => mark_owner L j (castEmbed _ _ hs p)) hp
    (SatelliteCrossOrientation.reverse D)
  rw [SatelliteCrossOrientation.rank_reverse,
    SatelliteCrossCertificates.prefix_rank D hD hl] at hw
  refine ⟨w,?_⟩
  simpa only [hb,hc,hr,hs,add_comm (bm L j*bw L i) (bm L i*bw L j)] using hw

/-- Both orientations use the same disjoint external-label interval. -/
theorem allocated_reverse (hCross : CrossProvider) (L : Layout) (E n : ℕ) (cap : ℕ → ℕ)
    (left right : Fin n → Block L) (z : Fin n)
    (hne : left z≠right z) (k : Fin 22)
    (hcap : cap z.val≤(profile k).e)
    (hb : (profile k).c=bw L (left z))
    (hc : (profile k).b=bw L (right z))
    (hr : (profile k).s=bm L (left z))
    (hs : (profile k).r=bm L (right z)) :
    let a := SatelliteProbeAllocation.source L cap E n left
    let b := SatelliteProbeAllocation.source L cap E n right
    ∃ w : Param L E → ℂ,
      bm L (left z)*bw L (right z)+bm L (right z)*bw L (left z)+
        3*SatelliteProbeAllocation.count cap E z.val≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L (left z) (right z))).map (eval w)).rank := by
  dsimp only
  exact reverse_blocks hCross L E _ _ (left z) (right z) hne k _
    ((SatelliteProbeAllocation.count_le cap E z.val).trans hcap)
    hb hc hr hs (SatelliteProbeAllocation.embed cap E z.val)
    (fun p => ⟨SatelliteProbeAllocation.source_embed L cap E n left z p,
      SatelliteProbeAllocation.source_embed L cap E n right z p⟩)

#print axioms reverse_blocks
#print axioms allocated_reverse

#print axioms from_blocks
#print axioms allocated_cross

end ResearchVerification.Friedland.SquareH2.SatelliteCrossBlocks
