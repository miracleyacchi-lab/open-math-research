import ResearchVerification.Friedland.SquareH2.TripleHeadRealization

/-! Combine the actual head and pair gates of the existing odd
schedule. The single remaining geometric input is a normalized
overmark rank witness; no additional genericity or compatibility
hypothesis is imposed on later blocks. -/

namespace ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration

open Matrix MvPolynomial GroupedPolynomialAssembly
open SquareWidthAnchors ScheduleLabelRealization
open TripleKernelGroupAssembly
open scoped BigOperators Classical

/-- Precisely the normalization of theorem (T) in the retained paper.
This proposition is an explicit argument, not a global axiom. -/
def NormalizedOvermark : Prop :=
  ∀ m d E : ℕ,5 ≤ m → 2*(m+d) ≤ 3*m-2 →
    ∃ s t : Fin m → ℂ,TripleUnmarkedCharts.Good s t ∧
      ∃ u : Param m d E → ℂ,
        min (3*m*m) ((m+d)*(2*m+1)+3*E) ≤ («partial» s t u).rank

variable {G : Type} [Fintype G] {n : ℕ}

/-- Actual numerical head condition on the same group identifiers
used by the pair witness. -/
structure HeadGate (b g : G → ℕ) (a m : ℕ) : Prop where
  own_ge : m ≤ EvenScheduleRealization.k b g 0
  own_le : 2*EvenScheduleRealization.k b g 0 ≤ 3*m-2
  total : EvenScheduleRealization.k b g 0+EvenScheduleRealization.B b g 0 ≤ expected a m
  out_le : EvenScheduleRealization.B b g 0 ≤ m
  singleton : ∀ j : OwnGroup b 0,g j.val ≤ 1
  carry : 3*(m*m-expected a m) ≤
    EvenScheduleRealization.k b g 0*(2*m-2)+EvenScheduleRealization.Sout b g 0
  gate : EvenScheduleRealization.B b g 0=0 ∨
    ∃ G₀ H : ℕ,(∀ j : OutGroup b g 0,g j.val ≤ G₀) ∧
      2*G₀ ≤ H ∧ OddCountSchedule.tripleRank m (expected a m-EvenScheduleRealization.B b g 0) H

/-- No two distinct own head labels can have the same receiver group,
since every own group contains at most one point. -/
omit [Fintype G] in
theorem own_group_injective (b g : G → ℕ)
    (h : ∀ j : OwnGroup b 0,g j.val ≤ 1) :
    Function.Injective (fun p : Own b g 0 => p.1.val) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ H
  have he : i=j := Subtype.ext H
  subst j
  have hx : x.val < g i.val := x.isLt
  have hy : y.val < g i.val := y.isLt
  have hg : g i.val ≤ 1 := h i
  have hxy : x=y := Fin.ext (by omega)
  subst y
  rfl

set_option maxHeartbeats 2500000 in
theorem local_head (hT : NormalizedOvermark) (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*n+1) (hm : 2*n+1 ≤ m)
    (hr : Nat.card (Points g)=expected (2*n+1) m)
    (hg : HeadGate b g (2*n+1) m) :
    ∃ v : P (Fin (2*n+1)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        OddPairScheduleRealization.block (owner b g) Sigma.fst
        (code (Points g)) 0).map (eval v)).mulVec := by
  classical
  let a := 2*n+1
  let r := expected a m
  let k := EvenScheduleRealization.k b g 0
  let B := EvenScheduleRealization.B b g 0
  let S := EvenScheduleRealization.Sout b g 0
  let d := k-m
  let E := r-B-k
  let O := OutGroup b g 0
  let L (j : O) := g j.val
  have hk : m ≤ k := hg.own_ge
  have hkd : m+d=k := by dsimp [d]; omega
  have htotal : k+B ≤ r := hg.total
  have hE : m+d+E=r-B := by dsimp [E]; omega
  have hE' : d+E=r-B-m := by omega
  have hcardOwn : Fintype.card (Own b g 0)=k := Nat.card_eq_fintype_card.symm
  have hcardExt : Fintype.card (Rest b g 0)=E := by
    rw [← Nat.card_eq_fintype_card,count_partition b g 0,hr]
    change r-k-B=r-B-k
    omega
  let ek : Marks m d ≃ Own b g 0 := Fintype.equivOfCardEq (by
    simp only [Marks,Fintype.card_sum,Fintype.card_fin,hcardOwn,hkd])
  let ee : Fin E ≃ Rest b g 0 := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcardExt])
  let label : TripleHeadRealization.Labels m d E L ≃ Points g :=
    (ek.sumCongr (ee.sumCongr (Equiv.refl (Σ j : O,Fin (L j))))).trans
      (partition b g 0)
  have hown (p : Marks m d) : owner b g (TripleHeadRealization.own L label p)=0 :=
    own_owner b g 0 (ek p)
  have hout (o : O) (j : Fin (L o)) :
      owner b g (TripleHeadRealization.outgoingLabel L label o j)=1 :=
    out_owner b g 0 ⟨o,j⟩
  have hgroup (o : O) (i j : Fin (L o)) :
      (TripleHeadRealization.outgoingLabel L label o i).1=
        (TripleHeadRealization.outgoingLabel L label o j).1 := rfl
  have hinj : Function.Injective (Sigma.fst ∘ TripleHeadRealization.own L label) := by
    intro p q h
    apply ek.injective
    apply own_group_injective b g hg.singleton
    exact h
  have hcardOut : Fintype.card (Σ j : O, Fin (L j))=B :=
    Nat.card_eq_fintype_card.symm
  have hB : GroupedScheduleCapacity.outgoingCount L=B := by
    rw [← hcardOut,Fintype.card_sigma]
    simp only [GroupedScheduleCapacity.outgoingCount,Fintype.card_fin]
  have hS : GroupedScheduleCapacity.carry L=S := rfl
  obtain ⟨s,t,hgood,u,hu⟩ := hT m d E (by omega) (by rw [hkd]; exact hg.own_le)
  have hRank : 3*m*m-(3*B+S) ≤ («partial» s t u).rank := by
    apply (rank_target a m k B S htotal hg.carry
      (SquareGroupedArithmetic.rounding_bounds a m (by omega) hm).1).trans
    simpa only [hkd,E,r] using hu
  have hdet : ∃ (w : Param m d E → ℂ) (y z : ∀ o,Fin (L o) → Fin m → ℂ),
      ∀ F : TripleOwnConormal.Tensor (Fin m),
        GroupedCollisionGlue.Conormal (ownX s t w) (ownY w) (ownZ w) F →
        TripleMinrankOpen.Radial (ext w) F →
        (∀ o,TripleGroupZPivot.Incident
          (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
          (y o) (z o)) → F=0 := by
    rcases hg.gate with hz|⟨G₀,H,hG,hneed,hgate⟩
    · change B=0 at hz
      have hzero : ∀ o,L o=0 := by
        intro o
        have hle := Finset.single_le_sum (f:=L) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ o)
        change L o ≤ GroupedScheduleCapacity.outgoingCount L at hle
        rw [hB,hz] at hle
        omega
      have hSzero : S=0 := by
        rw [← hS]
        simp [GroupedScheduleCapacity.carry,hzero]
      have hfull : 3*m*m ≤ («partial» s t u).rank := by
        simpa [hz,hSzero] using hRank
      exact ⟨u,fun _ _ _ => 0,fun _ _ _ => 0,
        fun F ho hp _ => terminal s t u hfull F ho hp⟩
    · obtain ⟨hH,hHm,hbudget,hdisj⟩ := hgate
      change 3*m+2 ≤ r-B at hbudget
      change H*(2*m-H) ≤ r-B ∨
        TripleLowRankCover.budget m H ≤ 2*(r-B-m) ∨
        (4*m-4 ≤ r-B ∧ TripleLowRankCover.budget m H ≤ 3*(r-B-m)) at hdisj
      exact detector s t hgood (by omega) L G₀ B S H hG hB hS
        ⟨u,hRank⟩ hH (by omega) hneed (by rw [hE]; exact hbudget)
        (by simpa only [hE,hE'] using hdisj)
  obtain ⟨w,y,z,hw⟩ := hdet
  exact TripleHeadRealization.realize OddPairScheduleRealization.block
    (owner b g) Sigma.fst (code (Points g)) (OddPairScheduleRealization.head (by omega))
    L label hown hout hgroup (code_injective _) hinj s t w y z hw

open EvenCountSchedule in
theorem numeric_head (C : Counts n) (m : ℕ) (hn : 0 < n) (G₀ H : ℕ)
    (h : OddCountSchedule.headNumeric C m ⟨0,hn⟩ G₀ H) :
    HeadGate (EvenCountSchedule.owner C) (size C) (2*n+1) m := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨hk,_⟩ := own_counts C i
  obtain ⟨hb,ht⟩ := out_counts C i
  obtain ⟨hmin,hmax,hfit,hB,hin,hout,hcarry,hgate⟩ := h
  refine ⟨by rw [← show i.val=0 from rfl,hk]; exact hmin,
    by rw [← show i.val=0 from rfl,hk]; exact hmax,
    by rw [← show i.val=0 from rfl,hk,hb]; exact hfit,
    by rw [← show i.val=0 from rfl,hb]; exact hB,
    own_bound C i 1 hin,?_,?_⟩
  · rw [← show i.val=0 from rfl,hk,ht]
    exact hcarry
  · rw [← show i.val=0 from rfl,hb]
    rcases hgate with h0|⟨hneed,hg⟩
    · exact Or.inl h0
    · exact Or.inr ⟨G₀,H,out_bound C i G₀ hout,hneed,hg⟩

/-- Endpoint for every finite arithmetic schedule already emitted.
Only the global normalized overmark rank theorem is an extra premise. -/
theorem bounded_of_valid (hT : NormalizedOvermark) (s m : ℕ) (hs : 0 < s)
    (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : OddCountSchedule.Valid s m hs rows) :
    BoundedSquare (2*s+1) m := by
  classical
  let C := EvenCountSchedule.counts s rows
  have hr := h.1
  have hhead := h.2.1
  have hcard : Nat.card (Points (EvenCountSchedule.size C))=expected (2*s+1) m := by
    rw [EvenCountSchedule.total_count]
    exact hr
  apply OddCountSchedule.bounded_of_valid_head s m hs ha hm rows
    h
  exact local_head hT (EvenCountSchedule.owner C) (EvenCountSchedule.size C) m ha hm hcard
    (numeric_head C m hs _ _ hhead)

#print axioms own_group_injective
#print axioms local_head
#print axioms numeric_head
#print axioms bounded_of_valid

end ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration
