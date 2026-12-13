import ResearchVerification.Friedland.SquareH2.SatelliteJetEmbedding
import ResearchVerification.Friedland.SquareH2.SatelliteCrossBlocks

/-! Actual macro placement of the jet witnesses. The only geometry
used is the previously certified local jet rank, embedded in the
union of the original anchor and the actual satellite group. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteJetBlocks

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteJetTemplates SatelliteJetPrefixApplication
open SatelliteJetLibrary
open scoped BigOperators Classical

attribute [local reducible] SatelliteJetLibrary.jointProfile SatelliteJetLibrary.crossProfile
attribute [local reducible] SatelliteSquareLayout.h SatelliteSquareLayout.t

def joinEmbed {A B C : Type} (e : A ↪ C) (f : B ↪ C)
    (hd : ∀ a b,e a≠f b) : (A ⊕ B) ↪ C where
  toFun := Sum.elim e f
  inj' := by
    intro a b H
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (e.injective H)
    · exact (hd a b H).elim
    · exact (hd b a H.symm).elim
    · exact congrArg Sum.inr (f.injective H)

/-- Concatenate the two actual, disjoint blocks without padding. -/
def coordUnion (L : Layout) (i j : Block L) (hne : i≠j) :
    Fin (bw L i+bw L j) ↪ Coord L :=
  (finSumFinEquiv.symm.toEmbedding).trans
    (joinEmbed (coordEmbed L i) (coordEmbed L j) (fun a b H =>
      hne (by simpa only [coord_owner] using congrArg (blockOfCoord L) H)))

def markUnion (L : Layout) (i j : Block L) (hne : i≠j) :
    Fin (bm L i+bm L j) ↪ Mark L :=
  (finSumFinEquiv.symm.toEmbedding).trans
    (joinEmbed (markEmbed L i) (markEmbed L j) (fun a b H =>
      hne (by simpa only [mark_owner] using congrArg (blockOfMark L) H)))

theorem coord_union_owner (L : Layout) (i j : Block L) (hne : i≠j)
    (q : Fin (bw L i+bw L j)) :
    blockOfCoord L (coordUnion L i j hne q)=if q.val<bw L i then i else j := by
  obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective q
  rcases p with p|p
  · have hp : ((finSumFinEquiv : Fin (bw L i) ⊕ Fin (bw L j) ≃ Fin (bw L i+bw L j)) (Sum.inl p)).val < bw L i := by
      simpa using p.isLt
    simp only [coordUnion,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply,joinEmbed,Function.Embedding.coeFn_mk,Sum.elim_inl,
      coord_owner,if_pos hp]
  · have hp : ¬((finSumFinEquiv : Fin (bw L i) ⊕ Fin (bw L j) ≃ Fin (bw L i+bw L j)) (Sum.inr p)).val < bw L i := by
      simp
    simp only [coordUnion,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply,joinEmbed,Function.Embedding.coeFn_mk,Sum.elim_inr,
      coord_owner,if_neg hp]

theorem mark_union_owner (L : Layout) (i j : Block L) (hne : i≠j)
    (q : Fin (bm L i+bm L j)) :
    blockOfMark L (markUnion L i j hne q)=if q.val<bm L i then i else j := by
  obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective q
  rcases p with p|p
  · have hp : ((finSumFinEquiv : Fin (bm L i) ⊕ Fin (bm L j) ≃ Fin (bm L i+bm L j)) (Sum.inl p)).val < bm L i := by
      simpa using p.isLt
    simp only [markUnion,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply,joinEmbed,Function.Embedding.coeFn_mk,Sum.elim_inl,
      mark_owner,if_pos hp]
  · have hp : ¬((finSumFinEquiv : Fin (bm L i) ⊕ Fin (bm L j) ≃ Fin (bm L i+bm L j)) (Sum.inr p)).val < bm L i := by
      simp
    simp only [markUnion,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply,joinEmbed,Function.Embedding.coeFn_mk,Sum.elim_inr,
      mark_owner,if_neg hp]

theorem anchor_bw (L : Layout) : bw L (anchorBlock L)=h L := by
  rfl
theorem anchor_bm (L : Layout) : bm L (anchorBlock L)=t L := by
  rfl

theorem anchor_count (L : Layout) : h L≠6 → t L≤h L := by
  intro H
  rcases anchor_shape L with H₀|H₀|H₀|H₀ <;> omega

theorem satellite_ne_anchor (L : Layout) (S : Block L) (hs : isSatellite L S) :
    anchorBlock L≠S := by
  intro H
  have hS : L.ordinary<S.val := hs
  have he : S.val=0 := (congrArg Fin.val H).symm
  omega

def coords (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) : Fin (b (h L) j) ↪ Coord L :=
  (SatelliteCrossBlocks.castEmbed _ _ (by simp [SatelliteJetTemplates.b,anchor_bw,hw])).trans
    (coordUnion L (anchorBlock L) S (satellite_ne_anchor L S hs))

def marks (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hm : bm L S=3*j) : Fin (r (t L) j) ↪ Mark L :=
  (SatelliteCrossBlocks.castEmbed _ _ (by simp [SatelliteJetTemplates.r,anchor_bm,hm])).trans
    (markUnion L (anchorBlock L) S (satellite_ne_anchor L S hs))

theorem coords_owner (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) (q : Fin (b (h L) j)) :
    blockOfCoord L (coords L S hs j hw q)=
      if q.val < h L then anchorBlock L else S := by
  unfold coords
  rw [Function.Embedding.trans_apply,coord_union_owner]
  have hv : ((SatelliteCrossBlocks.castEmbed (b (h L) j) _
      (by simp [SatelliteJetTemplates.b,anchor_bw,hw])) q).val = q.val := rfl
  rw [hv,anchor_bw]

theorem marks_owner (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hm : bm L S=3*j) (q : Fin (r (t L) j)) :
    blockOfMark L (marks L S hs j hm q)=
      if q.val < t L then anchorBlock L else S := by
  unfold marks
  rw [Function.Embedding.trans_apply,mark_union_owner]
  have hv : ((SatelliteCrossBlocks.castEmbed (r (t L) j) _
      (by simp [SatelliteJetTemplates.r,anchor_bm,hm])) q).val = q.val := rfl
  rw [hv,anchor_bm]

theorem own_support (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) (hm : bm L S=3*j)
    (p : Fin (r (t L) j)) (q : Fin (b (h L) j))
    (hn : ¬Move L (blockOfMark L (marks L S hs j hm p))
      (blockOfCoord L (coords L S hs j hw q))) :
    ¬markAllowed (h L) (t L) p.val q.val ∧
      (p.val<t L ∨ h L≤q.val) := by
  rw [coords_owner,marks_owner] at hn
  by_cases hp : p.val<t L
  · by_cases hq : q.val < h L
    · simp only [if_pos hp,if_pos hq] at hn
      exact (hn (Or.inl rfl)).elim
    · refine ⟨?_,Or.inl hp⟩
      unfold markAllowed
      rw [if_pos hp]
      split_ifs with h6
      · exact hq
      · have ht := anchor_count L h6
        omega
  · by_cases hq : q.val < h L
    · simp only [if_neg hp,if_pos hq] at hn
      exact (hn (Or.inr ⟨hs,rfl⟩)).elim
    · simp only [if_neg hp,if_neg hq] at hn
      exact (hn (Or.inl rfl)).elim

theorem probe_support (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) (q : Fin (b (h L) j)) :
    Move L S (blockOfCoord L (coords L S hs j hw q)) := by
  rw [coords_owner]
  split
  · exact Or.inr ⟨hs,rfl⟩
  · exact Or.inl rfl

theorem cross_left (L : Layout) (S : Block L) (hs : isSatellite L S) :
    sector L (anchorBlock L) S=sector L S S := by
  have hS : L.ordinary<S.val := hs
  have hn : S.val≠0 := by omega
  apply Fin.ext
  simp [sector,home,anchorBlock,hn,hS]

theorem cross_right (L : Layout) (S : Block L) (hs : isSatellite L S) :
    sector L S (anchorBlock L)=sector L S S := by
  have hS : L.ordinary<S.val := hs
  have hn : S.val≠0 := by omega
  apply Fin.ext
  simp [sector,home,anchorBlock,hn,hS]

theorem residual_sat (L : Layout) : isSatellite L (residualBlock L) := by
  simp [isSatellite,residualBlock]

theorem anchor_final (L : Layout) :
    sector L (anchorBlock L) (anchorBlock L)=
      sector L (residualBlock L) (residualBlock L) := by
  have H : L.ordinary<(residualBlock L).val := residual_sat L
  have hn : (residualBlock L).val≠0 := by omega
  apply Fin.ext
  simp [sector,home,anchorBlock,residualBlock,blocks,jet]

/-- Any two blocks from the union have the same cross home unless
both are the anchor. This is precisely the off-anchor projection. -/
theorem home_cross (L : Layout) (S : Block L) (hs : isSatellite L S)
    (u v : Bool) (hn : ¬(u=true ∧ v=true)) :
    sector L (if u then anchorBlock L else S) (if v then anchorBlock L else S)
      =sector L S S := by
  cases u <;> cases v <;> simp_all [cross_left L S hs,cross_right L S hs]

theorem home_joint (L : Layout) (u v : Bool) :
    sector L (if u then anchorBlock L else residualBlock L)
      (if v then anchorBlock L else residualBlock L)=
      sector L (residualBlock L) (residualBlock L) := by
  cases u <;> cases v <;>
    simp [cross_left L _ (residual_sat L),cross_right L _ (residual_sat L),anchor_final]

theorem full_width (L : Layout) (q : Fin L.full) :
    bw L (fullBlock L q)=6 ∧ bm L (fullBlock L q)=9 := by
  have hq := q.isLt
  have hn : (fullBlock L q).val≠0 := by simp [fullBlock]
  have ho : ¬isOrdinary L (fullBlock L q) := by
    simp [isOrdinary,fullBlock]
    omega
  have hr : fullBlock L q≠residualBlock L := by
    intro he
    have H := congrArg Fin.val he
    simp [fullBlock,residualBlock] at H
    omega
  simp [bw,bm,hn,ho,hr]

theorem residual_width (L : Layout) :
    bw L (residualBlock L)=2*L.residual.val ∧
      bm L (residualBlock L)=3*L.residual.val := by
  have hn : (residualBlock L).val≠0 := by simp [residualBlock]
  have ho : ¬isOrdinary L (residualBlock L) := by
    simp [isOrdinary,residualBlock]
  simp [bw,bm,hn,ho]

/-- The row and column placement of each full satellite jet is
proved from its actual coordinate threshold. -/
theorem full_rows (L : Layout) (S : Block L) (hs : isSatellite L S)
    (hw : bw L S=6)
    (q : {q : Row (h L) 3 0 // ¬SatelliteTileProjection.AnchorRow q}) :
    rowHome L (SatelliteJetEmbedding.rowMap L (coords L S hs 3 hw) q.val)=
      sector L S S := by
  have hq := q.property
  unfold SatelliteTileProjection.AnchorRow at hq
  change sector L (blockOfCoord L (coords L S hs 3 hw q.val.2.1))
    (blockOfCoord L (coords L S hs 3 hw q.val.2.2))=_
  rw [coords_owner,coords_owner]
  by_cases H : q.val.2.1.val<h L <;> by_cases K : q.val.2.2.val<h L
  · exact (hq ⟨H,K⟩).elim
  · simp [H,K,cross_left L S hs]
  · simp [H,K,cross_right L S hs]
  · simp [H,K]

theorem full_cols (L : Layout) (S : Block L) (hs : isSatellite L S)
    (hw : bw L S=6) (hm : bm L S=9) {f p l E : ℕ}
    (a b' : Fin E → Block L) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=S ∧ b' (ep p)=S)
    (q : {q : Orig (h L) (t L) 3 0 f p // SatelliteTileProjection.CrossCol l q}) :
    colHome L E a b' (SatelliteJetEmbedding.colMap L
      (coords L S hs 3 hw) (marks L S hs 3 hm) ep q.val
      (SatelliteJetEmbedding.cross_kept l q.val q.property))=sector L S S := by
  obtain ⟨q,hq⟩ := q
  rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
  · have h : ¬s.val < t L := by
      change t L ≤ s.val at hq
      omega
    simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,h]
  · change t L ≤ s.val ∨ h L ≤ k.val at hq
    by_cases H : s.val < t L <;> by_cases K : k.val < h L
    · omega
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_right L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_left L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,H,K]
  · change t L ≤ s.val ∨ h L ≤ k.val at hq
    by_cases H : s.val < t L <;> by_cases K : k.val < h L
    · omega
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_left L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_right L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,H,K]
  · exact False.elim hq
  · change s.val < l at hq
    simp [SatelliteJetEmbedding.colMap,colHome,(hp ⟨s.val,hq⟩).1,
      (hp ⟨s.val,hq⟩).2]

/-- Every full group uses one of the four original cross jet profiles,
with its exact allotted external-pair prefix. -/
theorem full_tile (hJet : JetCrossProvider) (L : Layout) (ha : L.anchor.val < 3) (q : Fin L.full) (E l : ℕ)
    (a b' : Fin E → Block L) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=fullBlock L q ∧ b' (ep p)=fullBlock L q)
    (hl : l≤(crossProfile L.anchor).p) :
    ∃ w : Param L E → ℂ,
      prefixCount (h L) 3 0 l (crossProfile L.anchor).baseRank
        (crossProfile L.anchor).fillRank-3*h L*h L≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L (fullBlock L q) (fullBlock L q))).map (eval w)).rank := by
  let S := fullBlock L q
  have hs : isSatellite L S := by
    simp [S,isSatellite,fullBlock]
    omega
  obtain ⟨hw,hm⟩ := full_width L q
  exact SatelliteJetEmbedding.full_cross hJet L a b' L.anchor ha (sector L S S) l hl
    (coords L S hs 3 hw) (marks L S hs 3 hm) ep
    (own_support L S hs 3 hw hm)
    (fun p k => by rw [(hp p).1,(hp p).2]; exact ⟨probe_support L S hs 3 hw k,probe_support L S hs 3 hw k⟩)
    (full_rows L S hs hw) (full_cols L S hs hw hm a b' ep hp)

/-- The final joint sector includes the actual anchor diagonal and
the actual residual group. All row and retained-column homes are
the final sector; zero residual satellites are included. -/
theorem joint_tile (hJoint : JointProvider) (L : Layout) (ha : L.anchor.val < 3) (E l : ℕ) (a b' : Fin E → Block L)
    (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=residualBlock L ∧ b' (ep p)=residualBlock L)
    (hl : l≤(jointProfile L.anchor L.residual 0).p) :
    ∃ w : Param L E → ℂ,
      prefixCount (h L) L.residual.val 0 l
        (jointProfile L.anchor L.residual 0).baseRank 0≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L (residualBlock L) (residualBlock L))).map (eval w)).rank := by
  let S := residualBlock L
  let j := L.residual.val
  have hs : isSatellite L S := residual_sat L
  obtain ⟨hw,hm⟩ := residual_width L
  apply SatelliteJetEmbedding.joint hJoint L a b' L.anchor ha L.residual
    (sector L S S) l hl (coords L S hs j hw) (marks L S hs j hm) ep
    (own_support L S hs j hw hm)
  · intro p k
    rw [(hp p).1,(hp p).2]
    exact ⟨probe_support L S hs j hw k,probe_support L S hs j hw k⟩
  · intro q
    change sector L (blockOfCoord L (coords L S hs j hw q.2.1))
      (blockOfCoord L (coords L S hs j hw q.2.2))=_
    rw [coords_owner,coords_owner]
    by_cases H : q.2.1.val<h L <;> by_cases K : q.2.2.val<h L <;>
      simp [H,K,S,cross_left L _ hs,cross_right L _ hs,anchor_final]
  · rintro ⟨q,hq⟩
    rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
    · simp only [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner]
      split <;> simp [S,anchor_final]
    · simp only [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner]
      by_cases H : s.val < t L <;> by_cases K : k.val < h L <;>
        simp [H,K,S,cross_left L _ hs,cross_right L _ hs,anchor_final]
    · simp only [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner]
      by_cases H : s.val < t L <;> by_cases K : k.val < h L <;>
        simp [H,K,S,cross_left L _ hs,cross_right L _ hs,anchor_final]
    · exact Fin.elim0 k
    · change s.val < l at hq
      simp [SatelliteJetEmbedding.colMap,colHome,(hp ⟨s.val,hq⟩).1,
        (hp ⟨s.val,hq⟩).2,S]

/-- The ordinary triple diagonal uses the same (h=3,j=0) joint
profile as the original paper. All its coordinates are in ONE
actual ordinary block. -/
theorem ordinary_tile (hJoint : JointProvider) (L : Layout) (q : Fin L.ordinary) (E l : ℕ)
    (a b' : Fin E → Block L) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=ordinaryBlock L q ∧ b' (ep p)=ordinaryBlock L q)
    (hl : l≤2) :
    ∃ w : Param L E → ℂ,
      min 27 (21+3*l)≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L (ordinaryBlock L q) (ordinaryBlock L q))).map (eval w)).rank := by
  let S := ordinaryBlock L q
  have ho : isOrdinary L S := by
    have H := q.isLt
    simp [S,isOrdinary,ordinaryBlock]
  have hn : S.val≠0 := Nat.ne_of_gt ho.1
  have hw : 3=bw L S := by simp [bw,hn,ho]
  have hm : 3=bm L S := by simp [bm,hn,ho]
  let ec : Fin 3 ↪ Coord L := (SatelliteCrossBlocks.castEmbed _ _ hw).trans (coordEmbed L S)
  let em : Fin 3 ↪ Mark L := (SatelliteCrossBlocks.castEmbed _ _ hm).trans (markEmbed L S)
  have hc (x : Fin 3) : blockOfCoord L (ec x)=S := coord_owner L S _
  have hM (x : Fin 3) : blockOfMark L (em x)=S := mark_owner L S _
  change ∃ w : Param L E → ℂ,prefixCount 3 0 0 l 21 0≤_
  apply SatelliteJetEmbedding.joint hJoint L a b' 0 (by decide) 0 (sector L S S) l hl ec em ep
  · intro s k H
    exact (H (by rw [hc,hM]; exact Or.inl rfl)).elim
  · intro p k
    rw [(hp p).1,(hp p).2,hc]
    exact ⟨Or.inl rfl,Or.inl rfl⟩
  · intro q
    simp [rowHome,SatelliteJetEmbedding.rowMap,hc]
  · rintro ⟨q,hq⟩
    rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,hM]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,hM,hc]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,hM,hc]
    · exact Fin.elim0 k
    · change s.val < l at hq
      simp [SatelliteJetEmbedding.colMap,colHome,(hp ⟨s.val,hq⟩).1,
        (hp ⟨s.val,hq⟩).2,S]

#print axioms own_support
#print axioms full_tile
#print axioms joint_tile
#print axioms ordinary_tile

end ResearchVerification.Friedland.SquareH2.SatelliteJetBlocks
