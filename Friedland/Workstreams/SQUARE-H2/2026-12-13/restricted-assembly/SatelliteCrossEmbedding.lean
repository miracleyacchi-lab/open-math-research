import ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily
import ResearchVerification.Friedland.SquareH2.SatelliteRestrictedProviders

/-! Embed the original ordinary cross certificates into the actual
shared polynomial matrix, with arbitrary original mark and coordinate
embeddings. The two mark sets must be in different macro blocks.
The local certificate has no separate or extra global factor labels. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossEmbedding

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily
open scoped BigOperators Classical


variable {b c r s e l E : ℕ}

def rowMap (L : Layout) (ey : Fin b ↪ Coord L) (ez : Fin c ↪ Coord L) :
    SatelliteCrossCertificates.Row b c → Rows L := fun q => (q.1,ey q.2.1,ez q.2.2)

def colMap (L : Layout) (ey : Fin b ↪ Coord L) (ez : Fin c ↪ Coord L)
    (er : Fin r ↪ Mark L) (es : Fin s ↪ Mark L) (ep : Fin l ↪ Fin E) :
    SatelliteCrossCertificates.Col b c r s l → Col L E
  | .inl (p,k) => .inl (er p,.inr (.inr (ez k)))
  | .inr (.inl (p,k)) => .inl (es p,.inr (.inl (ey k)))
  | .inr (.inr (p,k)) => .inr (ep p,k)

set_option maxHeartbeats 1500000 in
/-- Literal finite cross rank on one diagonal tile of the global
matrix. Unused factors at this specialization are zero. Generic
nonvanishing later combines this witness with all other tile witnesses. -/
theorem embed (L : Layout) (a b' : Fin E → Block L) (i j : Block L)
    (hij : i≠j)
    (ey : Fin b ↪ Coord L) (ez : Fin c ↪ Coord L)
    (er : Fin r ↪ Mark L) (es : Fin s ↪ Mark L) (ep : Fin l ↪ Fin E)
    (hY : ∀ k,blockOfCoord L (ey k)=i)
    (hZ : ∀ k,blockOfCoord L (ez k)=j)
    (hR : ∀ p,blockOfMark L (er p)=i)
    (hS : ∀ p,blockOfMark L (es p)=j)
    (hp : ∀ p,a (ep p)=i ∧ b' (ep p)=j)
    (D : SatelliteCrossCertificates.Data b c r s e) :
    ∃ w : Param L E → ℂ,
      ((SatelliteCrossCertificates.matrix (SatelliteCrossCertificates.prefixData D l)).map (Int.castRingHom ℂ)).rank≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L i j)).map (eval w)).rank := by
  classical
  let rx (p : Fin r) (k : Fin 3) : ℂ := SatelliteCrossCertificates.entry D.rx 3 p.val k.val
  let sx (p : Fin s) (k : Fin 3) : ℂ := SatelliteCrossCertificates.entry D.sx 3 p.val k.val
  let ry (p : Fin r) (k : Fin b) : ℂ := SatelliteCrossCertificates.entry D.ry b p.val k.val
  let sz (p : Fin s) (k : Fin c) : ℂ := SatelliteCrossCertificates.entry D.sz c p.val k.val
  let py (p : Fin l) (k : Fin b) : ℂ := SatelliteCrossCertificates.entry D.py b p.val k.val
  let pz (p : Fin l) (k : Fin c) : ℂ := SatelliteCrossCertificates.entry D.pz c p.val k.val
  let x (p : Mark L) : Fin 3 → ℂ := extend er rx p+extend es sx p
  let y := extend2 er ey ry
  let z := extend2 es ez sz
  let u := extend2 ep ey py
  let v := extend2 ep ez pz
  have hdisj (p : Fin r) (q : Fin s) : er p≠es q := by
    intro H
    exact hij ((hR p).symm.trans ((congrArg (blockOfMark L) H).trans (hS q)))
  have hxR (p : Fin r) : x (er p)=rx p := by
    have H : extend es sx (er p)=0 :=
      extend_zero es sx (er p) (fun q h => (hdisj p q h.symm).elim)
    simp [x,extend_apply,H]
  have hxS (p : Fin s) : x (es p)=sx p := by
    have H : extend er rx (es p)=0 :=
      extend_zero er rx (es p) (fun q h => (hdisj q p h).elim)
    simp [x,extend_apply,H]
  have hy : Supported L y := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',hR,hY]
    exact Or.inl rfl
  have hz : Supported L z := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',hS,hZ]
    exact Or.inl rfl
  have hu : ∀ p,ProbeAllowed L (a p) (u p) := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',(hp p').1,hY]
    exact Or.inl rfl
  have hv : ∀ p,ProbeAllowed L (b' p) (v p) := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',(hp p').2,hZ]
    exact Or.inl rfl
  let w := pack L E x y z u v
  refine ⟨w,?_⟩
  apply tile_rank_of_entries L E a b' (sector L i j)
    (rowMap L ey ez) (colMap L ey ez er es ep)
  · intro q
    simp [rowMap,rowHome,hY,hZ]
  · intro q
    rcases q with ⟨p,k⟩|⟨p,k⟩|⟨p,k⟩
    · simp [colMap,colHome,ownHome,hR,hZ]
    · simp [colMap,colHome,ownHome,hS,hY]
    · simp [colMap,colHome,(hp p).1,(hp p).2]
  · intro q col
    rw [show w=pack L E x y z u v from rfl,eval_pack L E a b' x y z u v hy hz hu hv]
    rcases col with ⟨p,k⟩|⟨p,k⟩|⟨p,k⟩
    · by_cases H : k=q.2.2
      · simp [rowMap,colMap,actual,ownEntry,H,hxR,y,extend2_apply,
          SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply,rx,ry,Int.cast_mul]
      · have hn : ez k≠ez q.2.2 := fun h => H (ez.injective h)
        simp [rowMap,colMap,actual,ownEntry,H,hn,SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply]
    · by_cases H : k=q.2.1
      · simp [rowMap,colMap,actual,ownEntry,H,hxS,z,extend2_apply,
          SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply,sx,sz,Int.cast_mul]
      · have hn : ey k≠ey q.2.1 := fun h => H (ey.injective h)
        simp [rowMap,colMap,actual,ownEntry,H,hn,SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply]
    · by_cases H : k=q.1
      · simp [rowMap,colMap,actual,H,u,v,extend2_apply,
          SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply,py,pz,Int.cast_mul]
      · simp [rowMap,colMap,actual,H,SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply]

open SatelliteCrossLibrary in
/-- All 22 original cross profiles, with actual embeddings and a
prefix of the original external pairs. This uses the literal
certificate rank, not a rank oracle. -/
theorem from_library (hCross : CrossProvider) (L : Layout) (a b' : Fin E → Block L) (i j : Block L)
    (hij : i≠j) (k : Fin 22) (hk : k.val < 7) (l : ℕ) (hl : l≤(profile k).e)
    (ey : Fin (profile k).b ↪ Coord L) (ez : Fin (profile k).c ↪ Coord L)
    (er : Fin (profile k).r ↪ Mark L) (es : Fin (profile k).s ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (hY : ∀ x,blockOfCoord L (ey x)=i)
    (hZ : ∀ x,blockOfCoord L (ez x)=j)
    (hR : ∀ x,blockOfMark L (er x)=i)
    (hS : ∀ x,blockOfMark L (es x)=j)
    (hp : ∀ p,a (ep p)=i ∧ b' (ep p)=j) :
    ∃ w : Param L E → ℂ,
      (profile k).r*(profile k).c+(profile k).s*(profile k).b+3*l≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L i j)).map (eval w)).rank := by
  obtain ⟨D,_,hD⟩ := hCross k hk
  obtain ⟨w,hw⟩ := embed L a b' i j hij ey ez er es ep hY hZ hR hS hp D
  rw [SatelliteCrossCertificates.prefix_rank D hD hl] at hw
  exact ⟨w,hw⟩

#print axioms embed
#print axioms from_library

end ResearchVerification.Friedland.SquareH2.SatelliteCrossEmbedding
