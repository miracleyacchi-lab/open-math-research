import ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily
import ResearchVerification.Friedland.SquareH2.SatelliteTileProjection

/-! Embed the actual perturbed finite jet factors into the common
square satellite family. No derivative or filler column is ever
mapped to a new global mark. Only the genuine tangent columns and
the actual radial prefix are accepted by the embedding. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteJetEmbedding

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily
open SatelliteJetTemplates SatelliteJetPrefixApplication
open scoped BigOperators Classical

variable {h t j f p l E : ℕ}

def rowMap (L : Layout) (ec : Fin (b h j) ↪ Coord L) (q : Row h j 0) : Rows L :=
  (q.1,ec q.2.1,ec q.2.2)

/-- Only genuine own columns and the used radial prefix. -/
def Kept (l : ℕ) : Orig h t j 0 f p → Prop
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr (s,_)) => s.val<l

instance (l : ℕ) : DecidablePred (Kept (h:=h) (t:=t) (j:=j) (f:=f) (p:=p) l) := by
  intro q
  rcases q with q|q|⟨s,k⟩ <;> unfold Kept <;> infer_instance

def colMap (L : Layout) (ec : Fin (b h j) ↪ Coord L)
    (em : Fin (r t j) ↪ Mark L) (ep : Fin l ↪ Fin E)
    (q : Orig h t j 0 f p) (hq : Kept l q) : Col L E := by
  rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
  · exact .inl (em s,.inl k)
  · exact .inl (em s,.inr (.inl (ec k)))
  · exact .inl (em s,.inr (.inr (ec k)))
  · exact False.elim hq
  · exact .inr (ep ⟨s.val,hq⟩,k)

theorem cross_kept (l : ℕ) (q : Orig h t j 0 f p)
    (hq : SatelliteTileProjection.CrossCol l q) : Kept l q := by
  rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩ <;>
    simp_all [Kept,SatelliteTileProjection.CrossCol]

set_option maxHeartbeats 2000000 in
/-- A retained submatrix of a literal finite jet witness is a
submatrix of the corresponding actual global sector. The inputs
hRows and hCols concern only coordinate/label placement, and hLong
and hProbe concern only the support. No new geometric rank premise. -/
theorem embed (L : Layout) (a b' : Fin E → Block L)
    (i : Fin (sectorCount L))
    (ec : Fin (b h j) ↪ Coord L) (em : Fin (r t j) ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (D : Data h t j 0 f p) (hs : Respects D) (eps : ℂ)
    (hLong : ∀ s : Fin (r t j),∀ k : Fin (b h j),
      ¬Move L (blockOfMark L (em s)) (blockOfCoord L (ec k)) →
        ¬markAllowed h t s.val k.val ∧ (s.val<t ∨ h≤k.val))
    (hProbe : ∀ s : Fin l,∀ k : Fin (b h j),
      Move L (a (ep s)) (blockOfCoord L (ec k)) ∧
        Move L (b' (ep s)) (blockOfCoord L (ec k)))
    {Q U : Type} [Fintype Q] [Fintype U]
    (qr : Q → Row h j 0) (qc : U → Orig h t j 0 f p)
    (hc : ∀ q,Kept l (qc q))
    (hRows : ∀ q,rowHome L (rowMap L ec (qr q))=i)
    (hCols : ∀ q,colHome L E a b' (colMap L ec em ep (qc q) (hc q))=i) :
    ∃ w : Param L E → ℂ,
      ((prefixMatrix D l eps).submatrix qr qc).rank≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b') i).map (eval w)).rank := by
  classical
  let x₀ (s : Fin (r t j)) (k : Fin 3) : ℂ := SatelliteJetTemplates.X D s k
  let y₀ (s : Fin (r t j)) (k : Fin (b h j)) : ℂ :=
    (Y D s k:ℂ)+eps*(dY D s k:ℂ)
  let z₀ (s : Fin (r t j)) (k : Fin (b h j)) : ℂ :=
    (Z D s k:ℂ)+eps*(dZ D s k:ℂ)
  let u₀ (s : Fin l) (k : Fin (b h j)) : ℂ := get D.py (b h j) s.val k.val
  let v₀ (s : Fin l) (k : Fin (b h j)) : ℂ := get D.pz (b h j) s.val k.val
  let x := extend em x₀
  let y := extend2 em ec y₀
  let z := extend2 em ec z₀
  let u := extend2 ep ec u₀
  let v := extend2 ep ec v₀
  have hy : Supported L y := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    have H := hLong s' k' (by simpa only [hS,hK] using hn)
    simp [y₀,hs.1 s' k' H.1,hs.2.2.1 s' k' H.2]
  have hz : Supported L z := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    have H := hLong s' k' (by simpa only [hS,hK] using hn)
    simp [z₀,hs.2.1 s' k' H.1,hs.2.2.2.1 s' k' H.2]
  have hu : ∀ s,ProbeAllowed L (a s) (u s) := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    exact (hn (by simpa only [hS,hK] using (hProbe s' k').1)).elim
  have hv : ∀ s,ProbeAllowed L (b' s) (v s) := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    exact (hn (by simpa only [hS,hK] using (hProbe s' k').2)).elim
  let w := pack L E x y z u v
  refine ⟨w,?_⟩
  apply tile_rank_of_entries L E a b' i
    (fun q => rowMap L ec (qr q)) (fun q => colMap L ec em ep (qc q) (hc q)) hRows hCols w
  intro q col
  rw [show w=pack L E x y z u v from rfl,eval_pack L E a b' x y z u v hy hz hu hv]
  change actual L E x y z u v (rowMap L ec (qr q)) (colMap L ec em ep (qc col) (hc col))=
    prefixMatrix D l eps (qr q) (qc col)
  generalize hQ : qr q=Q₀
  let col₀ : {u : Orig h t j 0 f p // Kept l u} := ⟨qc col,hc col⟩
  change actual L E x y z u v (rowMap L ec Q₀)
      (colMap L ec em ep col₀.val col₀.property)=
    prefixMatrix D l eps Q₀ col₀.val
  generalize hC : col₀=C₀
  rcases C₀ with ⟨C₀,Hkeep⟩
  rcases C₀ with ⟨s,k|k|k⟩|k|⟨s,k⟩
  · rw [own_column]
    by_cases H : k=Q₀.1 <;>
      simp [rowMap,colMap,actual,ownEntry,H,y,z,extend2_apply,y₀,z₀,GroupedCollisionGlue.tangent]
  · rw [own_column]
    by_cases H : k=Q₀.2.1
    · simp [rowMap,colMap,actual,ownEntry,H,x,z,extend_apply,extend2_apply,
        x₀,z₀,GroupedCollisionGlue.tangent]
    · have H' : ec k≠ec Q₀.2.1 := fun H' => H (ec.injective H')
      simp [rowMap,colMap,actual,ownEntry,H,H',GroupedCollisionGlue.tangent]
  · rw [own_column]
    by_cases H : k=Q₀.2.2
    · simp [rowMap,colMap,actual,ownEntry,H,x,y,extend_apply,extend2_apply,
        x₀,y₀,GroupedCollisionGlue.tangent]
    · have H' : ec k≠ec Q₀.2.2 := fun H' => H (ec.injective H')
      simp [rowMap,colMap,actual,ownEntry,H,H',GroupedCollisionGlue.tangent]
  · exact False.elim Hkeep
  · have hs' : s.val<l := Hkeep
    rw [radial_column]
    by_cases H : k=Q₀.1 <;>
      simp [rowMap,colMap,actual,H,hs',u,v,extend2_apply,u₀,v₀]

/-- For a joint tile there are no anchor-filler columns. The unused
radial suffix is actually zero, so its deletion loses no rank. -/
theorem joint_project (D : Data h t j 0 0 p) (l : ℕ) (eps : ℂ) :
    ((prefixMatrix D l eps).submatrix id
      (fun q : {q : Orig h t j 0 0 p // Kept l q} => q.val)).rank=
      (prefixMatrix D l eps).rank := by
  classical
  apply SatelliteTileProjection.rank_delete_zero_columns
  intro q hq row
  rcases q with q|q|⟨s,k⟩
  · exact (hq trivial).elim
  · exact Fin.elim0 q
  · have H : ¬s.val<l := hq
    rw [radial_column]
    simp [H]

/-- The full three-satellite cross profiles from the existing
library. The retained rows exclude the anchor diagonal; all
retained columns are genuine original arms. -/
theorem full_cross (hJet : JetCrossProvider) (L : Layout) (a b' : Fin E → Block L) (A : Fin 4) (ha : A.val < 3)
    (i : Fin (sectorCount L)) (l : ℕ)
    (hl : l≤(SatelliteJetLibrary.crossProfile A).p)
    (ec : Fin (b (SatelliteJetLibrary.crossProfile A).h 3) ↪ Coord L)
    (em : Fin (r (SatelliteJetLibrary.crossProfile A).t 3) ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (hLong : ∀ s : Fin (r (SatelliteJetLibrary.crossProfile A).t 3),
      ∀ k : Fin (b (SatelliteJetLibrary.crossProfile A).h 3),
      ¬Move L (blockOfMark L (em s)) (blockOfCoord L (ec k)) →
      ¬markAllowed (SatelliteJetLibrary.crossProfile A).h
        (SatelliteJetLibrary.crossProfile A).t s.val k.val ∧
        (s.val<(SatelliteJetLibrary.crossProfile A).t ∨
          (SatelliteJetLibrary.crossProfile A).h≤k.val))
    (hProbe : ∀ s : Fin l,∀ k : Fin (b (SatelliteJetLibrary.crossProfile A).h 3),
      Move L (a (ep s)) (blockOfCoord L (ec k)) ∧
        Move L (b' (ep s)) (blockOfCoord L (ec k)))
    (hRows : ∀ q : {q : Row (SatelliteJetLibrary.crossProfile A).h 3 0 //
        ¬SatelliteTileProjection.AnchorRow q},rowHome L (rowMap L ec q.val)=i)
    (hCols : ∀ q : {q : Orig (SatelliteJetLibrary.crossProfile A).h
        (SatelliteJetLibrary.crossProfile A).t 3 0
        (SatelliteJetLibrary.crossProfile A).f (SatelliteJetLibrary.crossProfile A).p //
        SatelliteTileProjection.CrossCol l q},
      colHome L E a b' (colMap L ec em ep q.val (cross_kept l q.val q.property))=i) :
    ∃ w : Param L E → ℂ,
      prefixCount (SatelliteJetLibrary.crossProfile A).h 3 0 l
        (SatelliteJetLibrary.crossProfile A).baseRank
        (SatelliteJetLibrary.crossProfile A).fillRank-
        3*(SatelliteJetLibrary.crossProfile A).h*(SatelliteJetLibrary.crossProfile A).h≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b') i).map (eval w)).rank := by
  classical
  obtain ⟨D,hs,eps,_,hprefix⟩ := SatelliteTileProjection.cross_library hJet A ha
  obtain ⟨w,hw⟩ := embed L a b' i ec em ep D hs eps hLong hProbe
    Subtype.val Subtype.val (fun q => cross_kept l q.val q.property) hRows hCols
  exact ⟨w,(hprefix l hl).trans hw⟩

/-- All square joint profiles, including a three-singleton diagonal
and the final anchor plus zero, one or two residual satellites. -/
theorem joint (hJoint : JointProvider) (L : Layout) (a b' : Fin E → Block L) (A : Fin 4) (ha : A.val < 3) (j₀ : Fin 3)
    (i : Fin (sectorCount L)) (l : ℕ)
    (hl : l≤(SatelliteJetLibrary.jointProfile A j₀ 0).p)
    (ec : Fin (b (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val) ↪ Coord L)
    (em : Fin (r (SatelliteJetLibrary.jointProfile A j₀ 0).t j₀.val) ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (hLong : ∀ s : Fin (r (SatelliteJetLibrary.jointProfile A j₀ 0).t j₀.val),
      ∀ k : Fin (b (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val),
      ¬Move L (blockOfMark L (em s)) (blockOfCoord L (ec k)) →
      ¬markAllowed (SatelliteJetLibrary.jointProfile A j₀ 0).h
        (SatelliteJetLibrary.jointProfile A j₀ 0).t s.val k.val ∧
        (s.val<(SatelliteJetLibrary.jointProfile A j₀ 0).t ∨
          (SatelliteJetLibrary.jointProfile A j₀ 0).h≤k.val))
    (hProbe : ∀ s : Fin l,∀ k : Fin (b (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val),
      Move L (a (ep s)) (blockOfCoord L (ec k)) ∧
        Move L (b' (ep s)) (blockOfCoord L (ec k)))
    (hRows : ∀ q : Row (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val 0,
      rowHome L (rowMap L ec q)=i)
    (hCols : ∀ q : {q : Orig (SatelliteJetLibrary.jointProfile A j₀ 0).h
        (SatelliteJetLibrary.jointProfile A j₀ 0).t j₀.val 0 0
        (SatelliteJetLibrary.jointProfile A j₀ 0).p // Kept l q},
      colHome L E a b' (colMap L ec em ep q.val q.property)=i) :
    ∃ w : Param L E → ℂ,
      prefixCount (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val 0 l
        (SatelliteJetLibrary.jointProfile A j₀ 0).baseRank 0≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b') i).map (eval w)).rank := by
  classical
  obtain ⟨D,hD,eps,_,hprefix⟩ := hJoint A ha j₀
  obtain ⟨w,hw⟩ := embed L a b' i ec em ep D hD eps hLong hProbe
    id Subtype.val (fun q => q.property) hRows hCols
  exact ⟨w,(hprefix l hl).trans ((joint_project D l eps).symm.le.trans hw)⟩

#print axioms embed
#print axioms full_cross
#print axioms joint

end ResearchVerification.Friedland.SquareH2.SatelliteJetEmbedding
