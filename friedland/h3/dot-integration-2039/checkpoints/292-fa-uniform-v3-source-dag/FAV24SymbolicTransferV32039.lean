import FAV24SymbolicChart2039
import FAV24GeneralTransferPlan2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

def packetPairFn (u : Fin r) (i : Fin (D.M (D.owner u))) : D.Pair :=
  ⟨(D.mark (D.owner u) i,u),D.owner_mark _ _⟩
theorem packetPair_inj (u : Fin r) : Function.Injective (D.packetPairFn u) := by
  intro i j h
  have hx := congrArg (fun q:D.Pair=>q.val.1) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective hx)).2
def packetPair (u : Fin r) : Fin (D.M (D.owner u))↪D.Pair :=
  ⟨D.packetPairFn u,D.packetPair_inj u⟩

def recipe (p : D.Transfer) :
    SlotRecipe2039 (D.M (D.owner p.1)) (b-D.M (D.next (D.owner p.1))) (D.d (D.owner p.1)) :=
  transferRecipe2039 (D.sourceEquiv p.1) p.2 (D.transferKind p)
    ((D.partitions (D.owner p.1)).mask (D.groupPos p.1).1 (D.localPos p.1))

theorem packetPairSelected (p : D.Transfer) :
    D.packetPair p.1 (D.sourceEquiv p.1 (.inr p.2))=D.q0 p := by
  apply Subtype.ext
  change (D.mark (D.owner p.1) (D.sourceEquiv p.1 (.inr p.2)),p.1)=(D.source p,p.1)
  rw [D.sourceEquiv_selected]
  rfl

theorem basisInl (p : D.Transfer) (i : Fin b) (h : D.src p i=true) :
    ∃j,D.basisEquiv p.1 i=.inl j := by
  unfold src at h
  cases he:D.basisEquiv p.1 i with
  | inl j => exact ⟨j,rfl⟩
  | inr j => simp [he] at h

theorem basisInr (p : D.Transfer) (i : Fin b) (h : D.src p i=false) :
    ∃j,D.basisEquiv p.1 i=.inr j := by
  unfold src at h
  cases he:D.basisEquiv p.1 i with
  | inl j => simp [he] at h
  | inr j => exact ⟨j,rfl⟩

theorem packetPairComplement (p : D.Transfer) (i : Fin b) (h : D.src p i=true) :
    ∃j,D.qs p i=D.packetPair p.1 (D.sourceEquiv p.1 (.inl j)) := by
  obtain ⟨j,hj⟩ := D.basisInl p i h
  refine ⟨j,?_⟩
  apply Subtype.ext
  simp only [qs,h,dif_pos]
  change (D.basis p i,p.1)=_
  unfold basis
  rw [hj]
  rfl

theorem packetPairSupport (p : D.Transfer) (q : D.Pair)
    (h : cofactorIndexSupport2039 D.src D.q0 D.qs q p) : q∈Set.range (D.packetPair p.1) := by
  rcases h with h|⟨i,hi,h⟩
  · exact ⟨D.sourceEquiv p.1 (.inr p.2),(D.packetPairSelected p).trans h.symm⟩
  · obtain ⟨j,hj⟩ := D.packetPairComplement p i hi
    exact ⟨D.sourceEquiv p.1 (.inl j),hj.symm.trans h.symm⟩

theorem packetPairDisjoint (p : D.Transfer) (i : Fin b) (h : D.src p i=true)
    (w : Fin (D.d (D.owner p.1))) :
    D.packetPair p.1 (D.sourceEquiv p.1 (.inr w))≠D.qs p i := by
  obtain ⟨j,eq⟩ := D.packetPairComplement p i h
  intro he
  rw [eq] at he
  have bad : (Sum.inr w : Fin (b-D.M (D.next (D.owner p.1)))⊕Fin (D.d (D.owner p.1)))=.inl j :=
    (D.sourceEquiv p.1).injective ((D.packetPair p.1).injective he)
  cases bad

theorem nextComplement (p : D.Transfer) (i : Fin b) (h : D.src p i=false) :
    ∃j,D.basis p i=D.mark (D.next (D.owner p.1)) j := by
  obtain ⟨j,hj⟩ := D.basisInr p i h
  refine ⟨j,?_⟩
  unfold basis
  rw [hj]
  rfl

/-- A true main point in the same packet is precisely one of the
original packet's main owner indices. This is a label identity, not a
claim of projected linear independence. -/
theorem globalMain_iff_ownerMain (u : Fin r) (z : Fin (D.M (D.owner u))) :
    (D.group (D.mark (D.owner u) z)=D.group u ∧
      (D.localPos (D.mark (D.owner u) z)).val<D.localK (D.mark (D.owner u) z)) ↔
    ∃j:Fin (D.localK u),
      (D.partitions (D.owner u)).mark (D.groupPos u).1
        (Fin.castLEEmb (show D.localK u≤D.localK u+D.localQ u by omega) j)=z := by
  let i:=D.owner u
  let g:=(D.groupPos u).1
  let k:=(D.partitions i).k g
  let q:=(D.partitions i).q g
  constructor
  · rintro ⟨hg,hk⟩
    obtain ⟨j',hj'⟩ := D.sameGroup_position u (D.mark i z) hg
    let j:Fin (k+q):=j'
    have hj : D.groupMark i g j=D.mark i z := hj'
    have hv : (D.localPos (D.mark i z)).val=j.val :=
      (congrArg (fun w=>(D.localPos w).val) hj.symm).trans (D.localPos_mark_val i g j)
    have hK : D.localK (D.mark i z)=k :=
      (congrArg D.localK hj.symm).trans (D.localK_mark i g j)
    have hlt : j.val<k := calc
      j.val=(D.localPos (D.mark i z)).val := hv.symm
      _ < D.localK (D.mark i z) := hk
      _ = k := hK
    let v:Fin k:=⟨j.val,hlt⟩
    have he : (Fin.castLEEmb (show k≤k+q by omega) v:Fin (k+q))=j := Fin.ext rfl
    have hmark : (D.partitions i).mark g j=z :=
      eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective hj)).2
    refine ⟨v,?_⟩
    exact (congrArg ((D.partitions i).mark g) he).trans hmark
  · rintro ⟨v,hv⟩
    let j : Fin (k+q) := Fin.castLEEmb (show k≤k+q by omega) v
    have hj : D.groupMark i g j=D.mark i z := congrArg (D.mark i) hv
    have hg : D.group (D.mark i z)=D.group u :=
      (congrArg D.group hj.symm).trans (D.group_mark i g j)
    have hpos : (D.localPos (D.mark i z)).val=v.val :=
      (congrArg (fun w=>(D.localPos w).val) hj.symm).trans (D.localPos_mark_val i g j)
    have hK : D.localK (D.mark i z)=k :=
      (congrArg D.localK hj.symm).trans (D.localK_mark i g j)
    have hlt : v.val<k := v.isLt
    have hread : (D.localPos (D.mark i z)).val<D.localK (D.mark i z) := calc
      (D.localPos (D.mark i z)).val=v.val := hpos
      _ < k := hlt
      _ = D.localK (D.mark i z) := hK.symm
    exact ⟨hg,hread⟩

theorem maskOwner (p : D.Transfer) (z : Fin (D.M (D.owner p.1))) :
    D.transferMask p (D.mark (D.owner p.1) z)=
      if D.transferKind p then (D.partitions (D.owner p.1)).mask (D.groupPos p.1).1 (D.localPos p.1) z
      else decide (z=D.sourceEquiv p.1 (.inr p.2)) := by
  unfold transferMask
  by_cases hk:D.transferKind p=true
  · rw [if_pos hk,if_pos hk]
    let i:=D.owner p.1
    let g:=(D.groupPos p.1).1
    let k:=(D.partitions i).k g
    let q:=(D.partitions i).q g
    let u:Fin (k+q):=(D.groupPos p.1).2
    have hu : k≤u.val := (of_decide_eq_true hk).1
    have hmask : (D.partitions i).mask g u z=
        decide (∃j:Fin k,(D.partitions i).mark g
          (Fin.castLEEmb (show k≤k+q by omega) j)=z) := by
      unfold OwnerPacketPartition2039.mask
      exact if_pos hu
    change decide (D.group (D.mark i z)=D.group p.1 ∧
        (D.localPos (D.mark i z)).val<D.localK (D.mark i z))=(D.partitions i).mask g u z
    rw [hmask]
    have iff' := D.globalMain_iff_ownerMain p.1 z
    by_cases h : D.group (D.mark i z)=D.group p.1 ∧
        (D.localPos (D.mark i z)).val<D.localK (D.mark i z)
    · exact (decide_eq_true h).trans (decide_eq_true (iff'.mp h)).symm
    · exact (decide_eq_false h).trans (decide_eq_false (fun hz=>h (iff'.mpr hz))).symm
  · rw [if_neg hk,if_neg hk,D.sourceEquiv_selected]
    by_cases eq:z=D.pickPos p
    · simp [eq,source]
    · have ne : D.mark (D.owner p.1) z≠D.source p :=
        fun h=>eq (eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective h)).2)
      simp [eq,ne]

/-- Every physical transfer recipe of the symbolic owner/group plan has
its exact actual cofactor realization, with no per-format coefficient
check. The receiver geometry supplies only the already proved real
quotient of its actual Y specialization. -/
def transferPlan (c : ℕ) (p : D.Transfer) :
    TransferRecipePlan2039 (D.physicalChart c) (D.dest p) p.1
      (D.mark (D.owner p.1)) (D.mark (D.next (D.owner p.1))) (D.recipe p) := by
  classical
  refine {
    p := p
    destEq := rfl
    evalEq := rfl
    localQ := D.packetPair p.1
    localPhysical := fun _=>rfl
    e := D.sourceEquiv p.1
    sel := p.2
    kind := D.transferKind p
    mask := (D.partitions (D.owner p.1)).mask (D.groupPos p.1).1 (D.localPos p.1)
    sign := (D.sign p:ℂ)
    nz := by exact_mod_cast D.signNZ p
    recipeEq := rfl
    selectEq := D.packetPairSelected p
    supportEq := D.packetPairSupport p
    disj := D.packetPairDisjoint p
    basisIndex := D.basisEquiv p.1
    basisEq := fun _=>rfl
    nextComplement := D.nextComplement p
    leadEq := ?_
  }
  intro x q hs
  have hh := D.physicalChart_lead c p q hs x
  rw [hh]
  obtain ⟨z,rfl⟩ := D.packetPairSupport p q hs
  unfold physicalLeadSelect2039
  rw [(D.packetPair p.1).injective.extend_apply]
  change (if x=D.dest p then (if D.transferMask p (D.mark (D.owner p.1) z) then (D.sign p:ℂ) else 0) else 0)=_
  rw [D.maskOwner]
end
end OwnerSystem2039
#print axioms OwnerSystem2039.globalMain_iff_ownerMain
#print axioms OwnerSystem2039.maskOwner
#print axioms OwnerSystem2039.transferPlan
end RectangularH3.FA2039S
