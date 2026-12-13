import ResearchVerification.Friedland.SquareH2.SatelliteCrossBlocks

/-! Different satellite groups require only the original 2-by-2
cross tile (three marks on each side, no probe). Replicate its
two factor tables on the distinct micro-satellite labels. The
selected original variation columns are then block diagonal after
reindexing by the pair of micro-satellite indices. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteMicroCross

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteCrossBlocks
open SatelliteCrossCertificates (Data Row FullBasis entry)
open scoped BigOperators Classical

variable {u v : ℕ}

abbrev B (n : ℕ) := Fin n × Fin 2
abbrev M (n : ℕ) := Fin n × Fin 3
abbrev Pair (u v : ℕ) := Fin u × Fin v

def coordEquiv (n : ℕ) : B n ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

def markEquiv (n : ℕ) : M n ≃ Fin (3*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 3))

/-- Every row in the macro cross belongs to one micro pair. -/
abbrev rows (u v : ℕ) := Σ _ : Pair u v,Row 2 2

abbrev cols (u v : ℕ) := Σ _ : Pair u v,SatelliteCrossCertificates.Col 2 2 3 3 0

/-- The actual literal cross matrix of repeated copies of the
small original witness. No matrix entry outside these factor
products is freely chosen. -/
noncomputable def microMatrix (D : Data 2 2 3 3 0) (u v : ℕ) :
    Matrix (rows u v) (cols u v) ℂ :=
  fun q c => if q.1=c.1 then (SatelliteCrossCertificates.matrix D q.2 c.2:ℂ) else 0

theorem micro_rank (D : Data 2 2 3 3 0) (hD : FullBasis D) (u v : ℕ) :
    (microMatrix D u v).rank=12*u*v := by
  classical
  have hcols : LinearIndependent ℂ (microMatrix D u v).col := by
    rw [Fintype.linearIndependent_iff]
    intro f hf c
    have hlocal : (∑ k : SatelliteCrossCertificates.Col 2 2 3 3 0,
        f ⟨c.1,k⟩ • ((SatelliteCrossCertificates.matrix D).map (Int.castRingHom ℂ)).col k)=0 := by
      funext i
      have H : (∑ q : cols u v, f q * microMatrix D u v ⟨c.1,i⟩ q)=0 := by
        simpa [Matrix.col] using congrFun hf (⟨c.1,i⟩ : rows u v)
      rw [Fintype.sum_sigma,Finset.sum_eq_single c.1] at H
      · simpa [microMatrix,Matrix.col,Matrix.map_apply] using H
      · intro d _ hd
        apply Finset.sum_eq_zero
        intro k _
        simp [microMatrix,Ne.symm hd]
      · intro h
        exact (h (Finset.mem_univ c.1)).elim
    exact Fintype.linearIndependent_iff.mp hD.2 (fun k => f ⟨c.1,k⟩) hlocal c.2
  rw [SatellitePrefixRank.rank_of_injective _ (Matrix.mulVec_injective_iff.mpr hcols),
    Fintype.card_sigma]
  simp [Pair,SatelliteCrossCertificates.Col,Fintype.card_prod,
    Finset.sum_const,mul_comm,mul_left_comm,mul_assoc]

set_option maxHeartbeats 2000000 in
/-- Place each repeated copy on the same actual mark and long-axis
coordinates of the corresponding macro block. The two different
macro blocks have disjoint labels. -/
theorem macro_cross (hCross : CrossProvider) (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (i j : Block L) (hij : i≠j) (u v : ℕ)
    (hwi : bw L i=2*u) (hwj : bw L j=2*v)
    (hmi : bm L i=3*u) (hmj : bm L j=3*v) :
    ∃ w : Param L E → ℂ,12*u*v≤
      ((tile (SatelliteGlobalFamily.matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L i j)).map (eval w)).rank := by
  classical
  obtain ⟨D,_,hD⟩ := hCross (0 : Fin 22) (by decide)
  change Data 2 2 3 3 0 at D
  let ey : B u ↪ Coord L := ((coordEquiv u).toEmbedding.trans
    (castEmbed _ _ hwi.symm)).trans (coordEmbed L i)
  let ez : B v ↪ Coord L := ((coordEquiv v).toEmbedding.trans
    (castEmbed _ _ hwj.symm)).trans (coordEmbed L j)
  let er : M u ↪ Mark L := ((markEquiv u).toEmbedding.trans
    (castEmbed _ _ hmi.symm)).trans (markEmbed L i)
  let es : M v ↪ Mark L := ((markEquiv v).toEmbedding.trans
    (castEmbed _ _ hmj.symm)).trans (markEmbed L j)
  have hY (q : B u) : blockOfCoord L (ey q)=i := coord_owner L i _
  have hZ (q : B v) : blockOfCoord L (ez q)=j := coord_owner L j _
  have hR (q : M u) : blockOfMark L (er q)=i := mark_owner L i _
  have hS (q : M v) : blockOfMark L (es q)=j := mark_owner L j _
  let rx (p : M u) (l : Fin 3) : ℂ := entry D.rx 3 p.2.val l.val
  let sx (p : M v) (l : Fin 3) : ℂ := entry D.sx 3 p.2.val l.val
  let ry (p : M u) (k : B u) : ℂ :=
    if p.1=k.1 then (entry D.ry 2 p.2.val k.2.val:ℂ) else 0
  let sz (p : M v) (k : B v) : ℂ :=
    if p.1=k.1 then (entry D.sz 2 p.2.val k.2.val:ℂ) else 0
  let x (p : Mark L) : Fin 3 → ℂ := extend er rx p+extend es sx p
  let y := extend2 er ey ry
  let z := extend2 es ez sz
  let rad : Fin E → Coord L → ℂ := fun _ _ => 0
  have hdisj (p : M u) (q : M v) : er p≠es q := by
    intro H
    exact hij ((hR p).symm.trans ((congrArg (blockOfMark L) H).trans (hS q)))
  have hxR (p : M u) : x (er p)=rx p := by
    have H : extend es sx (er p)=0 :=
      extend_zero es sx (er p) (fun q h => (hdisj p q h.symm).elim)
    simp [x,extend_apply,H]
  have hxS (p : M v) : x (es p)=sx p := by
    have H : extend er rx (es p)=0 :=
      extend_zero er rx (es p) (fun q h => (hdisj q p h).elim)
    simp [x,extend_apply,H]
  have hy : Supported L y := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exact (h (by rw [← hp',← hk',hR,hY]; exact Or.inl rfl)).elim
  have hz : Supported L z := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exact (h (by rw [← hp',← hk',hS,hZ]; exact Or.inl rfl)).elim
  let row (q : rows u v) : Rows L :=
    (q.2.1,ey (q.1.1,q.2.2.1),ez (q.1.2,q.2.2.2))
  let col (c : cols u v) : SatelliteSquareSupport.Col L E :=
    match c.2 with
    | .inl (p,k) => .inl (er (c.1.1,p),.inr (.inr (ez (c.1.2,k))))
    | .inr (.inl (p,k)) => .inl (es (c.1.2,p),.inr (.inl (ey (c.1.1,k))))
    | .inr (.inr (p,_)) => Fin.elim0 p
  let w := pack L E x y z rad rad
  refine ⟨w,?_⟩
  suffices H : (microMatrix D u v).rank≤((tile (SatelliteGlobalFamily.matrix L E a b) (rowHome L) (colHome L E a b) (sector L i j)).map (eval w)).rank by
    rwa [micro_rank D hD] at H
  apply tile_rank_of_entries L E a b (sector L i j) row col
    (by intro q; simp [row,rowHome,hY,hZ])
    (by
      rintro ⟨⟨p,q⟩,⟨s,k⟩|⟨s,k⟩|⟨s,k⟩⟩
      · simp [col,colHome,ownHome,hR,hZ]
      · simp [col,colHome,ownHome,hS,hY]
      · exact Fin.elim0 s)
    w (microMatrix D u v)
  intro q c
  rw [show w=pack L E x y z rad rad from rfl,
    eval_pack L E a b x y z rad rad hy hz (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  rcases q with ⟨⟨p,q⟩,l,k,n⟩
  rcases c with ⟨⟨p',q'⟩,⟨s,j'⟩|⟨s,j'⟩|⟨s,j'⟩⟩
  · change (if ez (q',j')=ez (q,n) then x (er (p',s)) l*y (er (p',s)) (ey (p,k)) else 0)=
      if (p,q)=(p',q') then (SatelliteCrossCertificates.matrix D (l,k,n) (.inl (s,j')):ℂ) else 0
    have hE : ez (q',j')=ez (q,n) ↔ q'=q ∧ j'=n := by
      constructor
      · intro H
        exact Prod.mk.inj (ez.injective H)
      · rintro ⟨rfl,rfl⟩
        rfl
    have hx : x (er (p',s)) l=rx (p',s) l := congrFun (hxR (p',s)) l
    have hY' : y (er (p',s)) (ey (p,k))=ry (p',s) (p,k) :=
      extend2_apply er ey ry (p',s) (p,k)
    rw [hx,hY']
    by_cases hp : p'=p
    · subst p'
      by_cases hq : q'=q
      · subst q'
        by_cases hj : j'=n
        · subst j'
          simp [ry,rx,SatelliteCrossCertificates.matrix,Int.cast_mul]
        · have hn : ez (q,j')≠ez (q,n) := fun H => hj (hE.mp H).2
          simp [hn,hj,SatelliteCrossCertificates.matrix]
      · have hn : ez (q',j')≠ez (q,n) := fun H => hq (hE.mp H).1
        have hpair : (p,q)≠(p,q') := fun H => hq (congrArg Prod.snd H).symm
        simp [hn,hpair]
    · have hpair : (p,q)≠(p',q') := fun H => hp (congrArg Prod.fst H).symm
      simp [ry,hp,hpair]
  · change (if ey (p',j')=ey (p,k) then x (es (q',s)) l*z (es (q',s)) (ez (q,n)) else 0)=
      if (p,q)=(p',q') then (SatelliteCrossCertificates.matrix D (l,k,n) (.inr (.inl (s,j'))):ℂ) else 0
    have hE : ey (p',j')=ey (p,k) ↔ p'=p ∧ j'=k := by
      constructor
      · intro H
        exact Prod.mk.inj (ey.injective H)
      · rintro ⟨rfl,rfl⟩
        rfl
    have hx : x (es (q',s)) l=sx (q',s) l := congrFun (hxS (q',s)) l
    have hZ' : z (es (q',s)) (ez (q,n))=sz (q',s) (q,n) :=
      extend2_apply es ez sz (q',s) (q,n)
    rw [hx,hZ']
    by_cases hq : q'=q
    · subst q'
      by_cases hp : p'=p
      · subst p'
        by_cases hj : j'=k
        · subst j'
          simp [sz,sx,SatelliteCrossCertificates.matrix,Int.cast_mul]
        · have hn : ey (p,j')≠ey (p,k) := fun H => hj (hE.mp H).2
          simp [hn,hj,SatelliteCrossCertificates.matrix]
      · have hn : ey (p',j')≠ey (p,k) := fun H => hp (hE.mp H).1
        have hpair : (p,q)≠(p',q) := fun H => hp (congrArg Prod.fst H).symm
        simp [hn,hpair]
    · have hpair : (p,q)≠(p',q') := fun H => hq (congrArg Prod.snd H).symm
      simp [sz,hq,hpair]
  · exact Fin.elim0 s

#print axioms micro_rank
#print axioms macro_cross

end ResearchVerification.Friedland.SquareH2.SatelliteMicroCross
