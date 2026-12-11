import ResearchVerification.Friedland.SquareH2.SatelliteSectorFibers
import ResearchVerification.Friedland.SquareH2.SatelliteTileCases

/-! Exact symbolic BudgetPlan for every square layout. Only bounded
anchor/residual types are enumerated. The number of ordinary and
full satellite blocks remains arbitrary. No geometric rank witness
is an assumption of this arithmetic module. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteBudgetPlan

open SatelliteSquareLayout SatelliteSquareSupport SatelliteSectorAccounting
open SatelliteSectorFibers SatelliteSectorDispatch
open SatelliteCrossLibrary (profile profile_card)
open SatelliteJetLibrary (crossDeficit jointDeficit)
open scoped BigOperators Nat Classical

theorem ordinary_index (L : Layout) (i : Block L) (hi : isOrdinary L i) :
    ∃ q : Fin L.ordinary,i=ordinaryBlock L q := by
  have h₀ := hi.1
  have h₁ := hi.2
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  apply Fin.ext
  change i.val=i.val-1+1
  omega

theorem full_index (L : Layout) (i : Block L)
    (hi : isSatellite L i) (hr : i≠residualBlock L) :
    ∃ q : Fin L.full,i=fullBlock L q := by
  have h₀ : L.ordinary < i.val := hi
  have h₁ := i.isLt
  change i.val < L.ordinary+L.full+2 at h₁
  have hn : i.val≠L.ordinary+L.full+1 := fun H => hr (Fin.ext H)
  refine ⟨⟨i.val-L.ordinary-1,by omega⟩,?_⟩
  apply Fin.ext
  change i.val=L.ordinary+1+(i.val-L.ordinary-1)
  omega

theorem ordinary_positive (L : Layout) (i : Block L) (hi : isOrdinary L i) :
    0 < L.ordinary := by
  have h₀ := hi.1
  have h₁ := hi.2
  omega

theorem ordinary_dims (L : Layout) (i : Block L) (hi : isOrdinary L i) :
    bw L i=3 ∧ bm L i=3 := by
  obtain ⟨q,rfl⟩ := ordinary_index L i hi
  exact ordinary_shape L q

theorem satellite_dims (L : Layout) (i : Block L) (hi : isSatellite L i) :
    ∃ u : ℕ,bw L i=2*u ∧ bm L i=3*u := by
  by_cases hr : i=residualBlock L
  · subst i
    exact ⟨L.residual.val,(residual_shape L).1,(residual_shape L).2⟩
  · obtain ⟨q,rfl⟩ := full_index L i hi hr
    exact ⟨3,(full_shape L q).1,(full_shape L q).2⟩

theorem neither_ordinary_nor_anchor (L : Layout) (i : Block L)
    (ho : ¬isOrdinary L i) (ha : i≠anchorBlock L) : isSatellite L i := by
  have h₀ : i.val≠0 := fun H => ha ((anchor_iff L i).mpr H)
  unfold isOrdinary at ho
  unfold isSatellite
  omega

/-- Exact finite profile lookup when the other block is a genuine
ordinary triple. Width zero is handled separately, and the
width-six/eight-mark anchor cannot coexist with an ordinary block. -/
theorem against_ordinary (L : Layout) (i : Block L) (hO : 0 < L.ordinary) :
    (bw L i=0 ∧ bm L i=0) ∨
    ∃ k : Fin 22,(profile k).b=bw L i ∧ (profile k).c=3 ∧
      (profile k).r=bm L i ∧ (profile k).s=3 := by
  rcases block_cases L i with hi|ho|hf|hr
  · subst i
    right
    have hbw : bw L (anchorBlock L)=h L := rfl
    have hbm : bm L (anchorBlock L)=t L := rfl
    have h6 : h L≠6 := by
      intro H
      have ha : L.anchor.val=3 := by
        change 3+L.anchor.val=6 at H
        omega
      have h := L.six_only ha
      omega
    rcases anchor_shape L with H|H|H|H
    · exact ⟨4,by rw [hbw,H.1]; rfl,rfl,by rw [hbm,H.2]; rfl,rfl⟩
    · exact ⟨5,by rw [hbw,H.1]; rfl,rfl,by rw [hbm,H.2]; rfl,rfl⟩
    · exact ⟨6,by rw [hbw,H.1]; rfl,rfl,by rw [hbm,H.2]; rfl,rfl⟩
    · exact (h6 H.1).elim
  · right
    obtain ⟨hw,hm⟩ := ordinary_dims L i ho
    exact ⟨4,by rw [hw]; rfl,rfl,by rw [hm]; rfl,rfl⟩
  · right
    have hs : isSatellite L i := hf.1
    have hne : i≠residualBlock L := by
      intro H
      have H' : i.val=L.ordinary+L.full+1 := congrArg Fin.val H
      have hF := hf.2
      omega
    obtain ⟨q,rfl⟩ := full_index L i hs hne
    obtain ⟨hw,hm⟩ := full_shape L q
    exact ⟨3,by rw [hw]; rfl,rfl,by rw [hm]; rfl,rfl⟩
  · subst i
    obtain ⟨hw,hm⟩ := residual_shape L
    have hj := L.residual.isLt
    have h : L.residual.val=0 ∨ L.residual.val=1 ∨ L.residual.val=2 := by omega
    rcases h with h|h|h
    · left
      rw [hw,hm,h]
      decide
    · right
      exact ⟨1,by rw [hw,h]; rfl,rfl,by rw [hm,h]; rfl,rfl⟩
    · right
      exact ⟨2,by rw [hw,h]; rfl,rfl,by rw [hm,h]; rfl,rfl⟩

/-- Every field below is an explicit arithmetic assertion about
one actual sector. This packages the same equalities before the
conversion of signed charges to natural numbers. -/
structure Located (L : Layout) (s : Sector L) where
  i : Block L
  j : Block L
  R : ℕ
  D : ℕ
  shape : TileCase L s i j R D
  row_eq : rowZ L s=(R:ℤ)
  deficit_eq : deficitZ L s=(D:ℤ)
  fit : D ≤ R
  divisible : s.val+1 < sectorCount L → D%3=0

theorem row_pure (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    rowZ L (homePair L p)=rowCharge L p :=
  push_pure L p (rowCharge L) H

theorem deficit_pure (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    deficitZ L (homePair L p)=deficitCharge L p :=
  push_pure L p (deficitCharge L) H

/-- A pure pair with zero width has zero row and deficit charge,
provided its marked count is also zero. -/
theorem empty_left (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hw : bw L i=0) (hm : bm L i=0) (hne : i≠j) :
    Nonempty (Located L (sector L i j)) := by
  refine ⟨⟨i,j,0,0,TileCase.empty _ _ _,?_,?_,by decide,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp [rowCharge,hw]
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    simp [deficitCharge,rowCharge,baseCharge,hw,hm,hne]

theorem empty_right (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hw : bw L j=0) (hm : bm L j=0) (hne : i≠j) :
    Nonempty (Located L (sector L i j)) := by
  refine ⟨⟨i,j,0,0,TileCase.empty _ _ _,?_,?_,by decide,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp [rowCharge,hw]
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    simp [deficitCharge,rowCharge,baseCharge,hw,hm,hne]

theorem forward (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hne : i≠j) (k : Fin 22)
    (hb : (profile k).b=bw L i) (hc : (profile k).c=bw L j)
    (hr : (profile k).r=bm L i) (hs : (profile k).s=bm L j) :
    Nonempty (Located L (sector L i j)) := by
  have hc' := profile_card k
  have hR : 3*(profile k).e ≤ 3*((profile k).b*(profile k).c) := by
    have hN := hc'
    simp only [Nat.mul_assoc] at hN
    omega
  refine ⟨⟨i,j,_,_,TileCase.forward i j hne k hb hc hr hs,?_,?_,hR,?_⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp [rowCharge,← hb,← hc,Nat.cast_mul,mul_assoc]
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    have hcI : ((profile k).r:ℤ)*(profile k).c+((profile k).s:ℤ)*(profile k).b+
        3*(profile k).e=3*(profile k).b*(profile k).c := by exact_mod_cast hc'
    simp only [deficitCharge,rowCharge,baseCharge,hne,if_false,add_zero,
      ← hb,← hc,← hr,← hs,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hcI]
  · intro _
    omega

theorem reverse (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hne : i≠j) (k : Fin 22)
    (hb : (profile k).c=bw L i) (hc : (profile k).b=bw L j)
    (hr : (profile k).s=bm L i) (hs : (profile k).r=bm L j) :
    Nonempty (Located L (sector L i j)) := by
  have hc' := profile_card k
  have hR : 3*(profile k).e ≤ 3*((profile k).b*(profile k).c) := by
    have hN := hc'
    simp only [Nat.mul_assoc] at hN
    omega
  refine ⟨⟨i,j,_,_,TileCase.reverse i j hne k hb hc hr hs,?_,?_,hR,?_⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp only [rowCharge,← hb,← hc,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    have hcI : ((profile k).r:ℤ)*(profile k).c+((profile k).s:ℤ)*(profile k).b+
        3*(profile k).e=3*(profile k).b*(profile k).c := by exact_mod_cast hc'
    simp only [deficitCharge,rowCharge,baseCharge,hne,if_false,add_zero,
      ← hb,← hc,← hr,← hs,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hcI]
  · intro _
    omega

theorem micro (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hne : i≠j) (hi : isSatellite L i) (hj : isSatellite L j) :
    Nonempty (Located L (sector L i j)) := by
  obtain ⟨u,hwi,hmi⟩ := satellite_dims L i hi
  obtain ⟨v,hwj,hmj⟩ := satellite_dims L j hj
  refine ⟨⟨i,j,12*u*v,0,TileCase.micro i j hne u v hwi hwj hmi hmj,?_,?_,
    Nat.zero_le _,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp only [rowCharge,hwi,hwj,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    simp only [deficitCharge,rowCharge,baseCharge,hwi,hwj,hmi,hmj,
      hne,if_false,add_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero]
    ring

theorem ordinary (L : Layout) (q : Fin L.ordinary)
    (H : key L (ordinaryBlock L q,ordinaryBlock L q)=.inl (ordinaryBlock L q,ordinaryBlock L q)) :
    Nonempty (Located L (sector L (ordinaryBlock L q) (ordinaryBlock L q))) := by
  let i := ordinaryBlock L q
  obtain ⟨hw,hm⟩ := ordinary_shape L q
  refine ⟨⟨i,i,27,6,TileCase.ordinary q,?_,?_,by decide,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,i))=_
    rw [row_pure L (i,i) H]
    norm_num [rowCharge,i,hw]
  · change deficitZ L (homePair L (i,i))=_
    rw [deficit_pure L (i,i) H]
    norm_num [deficitCharge,rowCharge,baseCharge,i,hw,hm]

/-- Every pure fiber, including an empty residual cross, is one
of the original ordinary profiles or the repeated micro case. -/
theorem pure (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j)) :
    Nonempty (Located L (sector L i j)) := by
  by_cases hij : i=j
  · subst j
    obtain ⟨q,rfl⟩ := ordinary_index L i (pure_diag_ordinary L i H)
    exact ordinary L q H
  · by_cases hj : isOrdinary L j
    · obtain ⟨hw,hm⟩ := ordinary_dims L j hj
      rcases against_ordinary L i (ordinary_positive L j hj) with ⟨h0,h1⟩|⟨k,hb,hc,hr,hs⟩
      · exact empty_left L i j H h0 h1 hij
      · exact forward L i j H hij k hb (hc.trans hw.symm) hr (hs.trans hm.symm)
    · by_cases hi : isOrdinary L i
      · obtain ⟨hw,hm⟩ := ordinary_dims L i hi
        rcases against_ordinary L j (ordinary_positive L i hi) with ⟨h0,h1⟩|⟨k,hb,hc,hr,hs⟩
        · exact empty_right L i j H h0 h1 hij
        · exact reverse L i j H hij k (hc.trans hw.symm) hb (hs.trans hm.symm) hr
      · have hia : i≠anchorBlock L := by
          intro Ha
          have hja : j≠anchorBlock L := fun Hb => hij (Ha.trans Hb.symm)
          have hjs := neither_ordinary_nor_anchor L j hj hja
          exact (pure_not_anchor_sat L (i,j) H).1 ⟨Ha,hjs⟩
        have hja : j≠anchorBlock L := by
          intro Hb
          have his := neither_ordinary_nor_anchor L i hi hia
          exact (pure_not_anchor_sat L (i,j) H).2 ⟨Hb,his⟩
        exact micro L i j H hij (neither_ordinary_nor_anchor L i hi hia)
          (neither_ordinary_nor_anchor L j hj hja)

private theorem diag_charge (L : Layout) (i : Block L) :
    deficitCharge L (i,i)=
      3*(bw L i:ℤ)*(bw L i:ℤ)-
      ((bm L i:ℤ)*(bw L i:ℤ)+(bm L i:ℤ)*(bw L i:ℤ)+(bm L i:ℤ)) := by
  change 3*(bw L i:ℤ)*(bw L i:ℤ)-
    ((bm L i:ℤ)*(bw L i:ℤ)+(bm L i:ℤ)*(bw L i:ℤ)+
      (if i=i then (bm L i:ℤ) else 0))=_
  rw [if_pos rfl]

private theorem cross_charge (L : Layout) (i j : Block L) (hne : i≠j) :
    deficitCharge L (i,j)=
      3*(bw L i:ℤ)*(bw L j:ℤ)-
      ((bm L i:ℤ)*(bw L j:ℤ)+(bm L j:ℤ)*(bw L i:ℤ)) := by
  change 3*(bw L i:ℤ)*(bw L j:ℤ)-
    ((bm L i:ℤ)*(bw L j:ℤ)+(bm L j:ℤ)*(bw L i:ℤ)+
      (if i=j then (bm L i:ℤ) else 0))=_
  rw [if_neg hne,add_zero]

private theorem full_arithmetic (a : Fin 4) :
    let h : ℤ := SatelliteJetLibrary.anchorWidth a
    let t : ℤ := SatelliteJetLibrary.anchorMarks a
    3*6*6+3*h*6+3*6*h=(Profiles.crossRows a:ℤ) ∧
      (3*6*6-(9*6+9*6+9))+
      (3*h*6-(t*6+9*h))+(3*6*h-(9*h+t*6))=(crossDeficit a:ℤ) := by
  fin_cases a <;> norm_num [Profiles.crossRows,crossDeficit,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetTemplates.n,
    SatelliteJetTemplates.b,SatelliteJetTemplates.c]

private theorem joint_arithmetic (a : Fin 4) (j : Fin 3) :
    let h : ℤ := SatelliteJetLibrary.anchorWidth a
    let t : ℤ := SatelliteJetLibrary.anchorMarks a
    let u : ℤ := (2*j.val : ℕ)
    let v : ℤ := (3*j.val : ℕ)
    3*u*u+3*h*u+3*u*h+3*h*h=(Profiles.jointRows a j:ℤ) ∧
      (3*u*u-(v*u+v*u+v))+
      (3*h*u-(t*u+v*h))+(3*u*h-(v*h+t*u))+
      (3*h*h-(t*h+t*h+t))=(jointDeficit a j 0:ℤ) := by
  fin_cases a <;> fin_cases j <;> norm_num [Profiles.jointRows,jointDeficit,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetLibrary.anchorCorank,
    SatelliteJetTemplates.n,SatelliteJetTemplates.b,SatelliteJetTemplates.c]

/-- Sum the three actual macro pairs before truncating the signed deficit. -/
theorem full_charge (L : Layout) (q : Fin L.full) :
    let S := fullBlock L q
    rowZ L (sector L S S)=(Profiles.crossRows L.anchor:ℤ) ∧
      deficitZ L (sector L S S)=(crossDeficit L.anchor:ℤ) := by
  let S := fullBlock L q
  change rowZ L (sector L S S)=_ ∧ deficitZ L (sector L S S)=_
  have hS : isSatellite L S := by
    change L.ordinary < L.ordinary+1+q.val
    omega
  have hne : S≠anchorBlock L := sat_ne_anchor L S hS
  have hr : S≠residualBlock L := by
    intro H
    have HH : L.ordinary+1+q.val=L.ordinary+L.full+1 := congrArg Fin.val H
    have hq := q.isLt
    omega
  obtain ⟨hw,hm⟩ := full_shape L q
  change bw L S=6 at hw
  change bm L S=9 at hm
  have ha : bw L (anchorBlock L)=h L := rfl
  have ht : bm L (anchorBlock L)=t L := rfl
  constructor
  · unfold rowZ
    rw [push_jet L S hS,if_neg hr,add_zero]
    change 3*(bw L S:ℤ)*(bw L S:ℤ)+
      3*(bw L (anchorBlock L):ℤ)*(bw L S:ℤ)+
      3*(bw L S:ℤ)*(bw L (anchorBlock L):ℤ)=_
    rw [hw,ha]
    exact (full_arithmetic L.anchor).1
  · unfold deficitZ
    rw [push_jet L S hS,if_neg hr,add_zero,
      diag_charge L S,cross_charge L (anchorBlock L) S (Ne.symm hne),
      cross_charge L S (anchorBlock L) hne]
    rw [hw,hm,ha,ht]
    exact (full_arithmetic L.anchor).2

theorem joint_charge (L : Layout) :
    let S := residualBlock L
    rowZ L (sector L S S)=(Profiles.jointRows L.anchor L.residual:ℤ) ∧
      deficitZ L (sector L S S)=(jointDeficit L.anchor L.residual 0:ℤ) := by
  let S := residualBlock L
  change rowZ L (sector L S S)=_ ∧ deficitZ L (sector L S S)=_
  have hS : isSatellite L S := residual_isSatellite L
  have hne : S≠anchorBlock L := sat_ne_anchor L S hS
  obtain ⟨hw,hm⟩ := residual_shape L
  change bw L S=2*L.residual.val at hw
  change bm L S=3*L.residual.val at hm
  have ha : bw L (anchorBlock L)=h L := rfl
  have ht : bm L (anchorBlock L)=t L := rfl
  have hr : S=residualBlock L := rfl
  constructor
  · unfold rowZ
    rw [push_jet L S hS,if_pos hr]
    change 3*(bw L S:ℤ)*(bw L S:ℤ)+
      3*(bw L (anchorBlock L):ℤ)*(bw L S:ℤ)+
      3*(bw L S:ℤ)*(bw L (anchorBlock L):ℤ)+
      3*(bw L (anchorBlock L):ℤ)*(bw L (anchorBlock L):ℤ)=_
    rw [hw,ha]
    exact (joint_arithmetic L.anchor L.residual).1
  · unfold deficitZ
    rw [push_jet L S hS,if_pos hr,
      diag_charge L S,cross_charge L (anchorBlock L) S (Ne.symm hne),
      cross_charge L S (anchorBlock L) hne,diag_charge L (anchorBlock L)]
    rw [hw,hm,ha,ht]
    exact (joint_arithmetic L.anchor L.residual).2

theorem full_bounds (a : Fin 4) :
    crossDeficit a ≤ Profiles.crossRows a ∧ crossDeficit a%3=0 := by
  fin_cases a <;> decide +revert

theorem joint_bounds (a : Fin 4) (j : Fin 3) :
    jointDeficit a j 0 ≤ Profiles.jointRows a j := by
  fin_cases a <;> fin_cases j <;> decide +revert

theorem full (L : Layout) (q : Fin L.full) :
    Nonempty (Located L (sector L (fullBlock L q) (fullBlock L q))) := by
  obtain ⟨hR,hD⟩ := full_charge L q
  exact ⟨⟨fullBlock L q,fullBlock L q,_,_,TileCase.full q,hR,hD,
    (full_bounds L.anchor).1,fun _ => (full_bounds L.anchor).2⟩⟩

theorem joint (L : Layout) :
    Nonempty (Located L (sector L (residualBlock L) (residualBlock L))) := by
  obtain ⟨hR,hD⟩ := joint_charge L
  refine ⟨⟨residualBlock L,residualBlock L,_,_,TileCase.joint,hR,hD,
    joint_bounds L.anchor L.residual,?_⟩⟩
  intro H
  have he := final_value L
  omega

theorem exists_located (L : Layout) (s : Sector L) : Nonempty (Located L s) := by
  classical
  by_cases hs : ∃ p : Pair L,homePair L p=s
  · obtain ⟨p,rfl⟩ := hs
    rcases he : key L p with q|S
    · have hp := pure_key L p q he
      subst q
      exact pure L p.1 p.2 he
    · have hS := jet_key_satellite L p S he
      have H : homePair L p=sector L S S := by
        change homePair L p=homePair L (S,S)
        rw [home_eq_iff,he,jet_self L S hS]
      rw [H]
      by_cases hr : S=residualBlock L
      · subst S
        exact joint L
      · obtain ⟨q,rfl⟩ := full_index L S hS hr
        exact full L q
  · have hn : ∀ p : Pair L,homePair L p≠s := fun p H => hs ⟨p,H⟩
    refine ⟨⟨anchorBlock L,anchorBlock L,0,0,TileCase.empty _ _ _,?_,?_,
      by decide,fun _ => rfl⟩⟩
    · exact push_empty L s (rowCharge L) hn
    · exact push_empty L s (deficitCharge L) hn

theorem located_row {L : Layout} {s : Sector L} (C : Located L s) :
    rows L s=C.R := by
  unfold rows
  rw [C.row_eq]
  simp

theorem located_deficit {L : Layout} {s : Sector L} (C : Located L s) :
    deficits L s=C.D := by
  unfold deficits
  rw [C.deficit_eq]
  simp

/-- All sector conditions, for arbitrary numbers of full and
ordinary groups, have been reduced to exact arithmetic above. -/
noncomputable def plan (L : Layout) : BudgetPlan L := by
  classical
  let C (s : Sector L) := Classical.choice (exists_located L s)
  refine ⟨fun s => (C s).i,fun s => (C s).j,?_,?_,?_,?_⟩
  · intro s
    rw [(C s).deficit_eq]
    positivity
  · intro s
    rw [located_deficit (C s),located_row (C s)]
    exact (C s).fit
  · intro s hs
    rw [located_deficit (C s)]
    exact (C s).divisible hs
  · intro s
    rw [located_row (C s),located_deficit (C s)]
    exact (C s).shape

theorem all_plans : ∀ L : Layout,Nonempty (BudgetPlan L) :=
  fun L => ⟨plan L⟩

#print axioms exists_located
#print axioms all_plans

end ResearchVerification.Friedland.SquareH2.SatelliteBudgetPlan
