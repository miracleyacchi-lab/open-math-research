import CenteredPairedDomain
import CenteredAdjacentEndpointCheck

namespace RectangularH3.Centered.ResidueGridAudit

structure DemandBox where
  key : ReceiptKey
  lo : Int
  hi : Int

def DemandBox.Covers (x y : DemandBox) : Prop :=
  x.key=y.key ∧ x.lo≤y.lo ∧ y.hi≤x.hi

theorem DemandBox.covers_self (x : DemandBox) : x.Covers x :=
  ⟨rfl,Int.le_refl _,Int.le_refl _⟩

theorem DemandBox.covers_trans {x y z : DemandBox} (h : x.Covers y) (h' : y.Covers z) :
    x.Covers z :=
  ⟨h.1.trans h'.1,Int.le_trans h.2.1 h'.2.1,Int.le_trans h'.2.2 h.2.2⟩

def mergeDemand (q : DemandBox) : List DemandBox → List DemandBox
  | [] => [q]
  | r::rs => if q.key=r.key then ⟨q.key,min q.lo r.lo,max q.hi r.hi⟩::rs
    else r::mergeDemand q rs

theorem mergeDemand_new (q : DemandBox) (rs : List DemandBox) :
    ∃ r ∈ mergeDemand q rs, r.Covers q := by
  induction rs with
  | nil => exact ⟨q,by simp [mergeDemand],q.covers_self⟩
  | cons x xs ih =>
    by_cases he : q.key=x.key
    · refine ⟨⟨q.key,min q.lo x.lo,max q.hi x.hi⟩,?_,rfl,min_le_left _ _,le_max_left _ _⟩
      simp [mergeDemand,he]
    · obtain ⟨y,hy,h⟩ := ih
      exact ⟨y,by simp [mergeDemand,he,hy],h⟩

theorem mergeDemand_preserve (q r : DemandBox) (rs : List DemandBox) (hr : r∈rs) :
    ∃ t ∈ mergeDemand q rs, t.Covers r := by
  induction rs with
  | nil => simp at hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with he | ht
    · subst x
      by_cases hk : q.key=r.key
      · refine ⟨⟨q.key,min q.lo r.lo,max q.hi r.hi⟩,?_,hk,min_le_right _ _,le_max_right _ _⟩
        simp [mergeDemand,hk]
      · exact ⟨r,by simp [mergeDemand,hk],r.covers_self⟩
    · by_cases hk : q.key=x.key
      · exact ⟨r,by simp [mergeDemand,hk,ht],r.covers_self⟩
      · obtain ⟨y,hy,hh⟩ := ih ht
        exact ⟨y,by simp [mergeDemand,hk,hy],hh⟩

def compressDemand : List DemandBox → List DemandBox
  | [] => []
  | x::xs => mergeDemand x (compressDemand xs)

theorem compressDemand_covers (r : DemandBox) (rs : List DemandBox) (hr : r∈rs) :
    ∃ x ∈ compressDemand rs, x.Covers r := by
  induction rs with
  | nil => simp at hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with he | ht
    · subst x
      exact mergeDemand_new _ _
    · obtain ⟨y,hy,h⟩ := ih ht
      obtain ⟨z,hz,h'⟩ := mergeDemand_preserve x y (compressDemand xs) hy
      exact ⟨z,hz,DemandBox.covers_trans h' h⟩

def demandAccepted (table : ReceiptKey → Option IntervalReceipt) (q : DemandBox) : Bool :=
  decide ((receiptBox (table q.key)).1≤q.lo ∧ q.hi≤(receiptBox (table q.key)).2)

theorem demandAccepted_of_grouped {table : ReceiptKey → Option IntervalReceipt}
    {rs : List DemandBox} {q : DemandBox}
    (ok : (compressDemand rs).all (demandAccepted table)=true) (hq : q∈rs) :
    demandAccepted table q=true := by
  obtain ⟨z,hz,h⟩ := compressDemand_covers q rs hq
  obtain ⟨he,hlo,hhi⟩ := h
  have hz' := List.all_eq_true.mp ok z hz
  simp only [demandAccepted,decide_eq_true_eq,he] at hz' ⊢
  exact ⟨Int.le_trans hz'.1 hlo,Int.le_trans hhi hz'.2⟩

def demandFor (a r m d k N A B C shift : Int) (l h p : Int) : DemandBox :=
  let U := phaseTarget a r N A B C shift
  ⟨rawKey a r m d k l p,parityLo (U h) p,parityHi (U l) p⟩

def endpointDemands (a r m d k N A B C shift g : Int) : List DemandBox :=
  (adjacentPairs a r).flatMap fun (l,v) =>
    ([0,1] : List Int).filterMap fun p =>
      let q := demandFor a r m d k N A B C shift l (v-g) p
      if q.lo≤q.hi then some q else none

theorem checkAdjacent_of_demands
    (a r m d k N A B C shift g : Int) (table : ReceiptKey → Option IntervalReceipt)
    (ok : ∀ q∈endpointDemands a r m d k N A B C shift g, demandAccepted table q=true) :
    checkAdjacentEndpoints a r m d k N A B C shift g table=true := by
  unfold checkAdjacentEndpoints
  apply List.all_eq_true.mpr
  rintro ⟨l,v⟩ hp
  have h (p : Int) (hpar : p∈([0,1] : List Int)) :
      checkAdjacentRow a r m d k N A B C shift table l (v-g) p=true := by
    let q := demandFor a r m d k N A B C shift l (v-g) p
    change (if q.lo≤q.hi then demandAccepted table q else true) = true
    split
    · rename_i hwidth
      apply ok
      apply List.mem_flatMap.mpr
      refine ⟨(l,v),hp,?_⟩
      apply List.mem_filterMap.mpr
      refine ⟨p,hpar,?_⟩
      change (if q.lo≤q.hi then some q else none)=some q
      rw [if_pos hwidth]
    · rfl
  simp only [Bool.and_eq_true]
  exact ⟨h 0 (by simp),h 1 (by simp)⟩

def shapeDemands (a b c : Nat) : List DemandBox :=
  if pairedShape a b c then
    let e := envelopeFor a b c
    endpointDemands e.a e.r e.m e.d e.k e.N e.A e.B e.C e.shift e.g
  else []

def shapeScalarChecks (a b c : Nat) : Bool :=
  if pairedShape a b c then
    let e := envelopeFor a b c
    decide (0<e.a ∧ 0<e.g ∧ e.g∣e.a ∧ e.g∣e.r ∧ 0≤e.N)
  else true

def widthDemands (a b : Nat) : List DemandBox :=
  let L := a+b-2
  (List.range L).flatMap (fun t => shapeDemands a b (L+t))

def checkGroupedWidth (a b : Nat) : Bool :=
  let L := a+b-2
  (List.range L).all (fun t => shapeScalarChecks a b (L+t)) &&
    (compressDemand (widthDemands a b)).all (demandAccepted (indexedReceipt receiptBins))

theorem grouped_width_mass (a b c : Nat) (hd : pairedShape a b c=true)
    (hw : checkGroupedWidth a b=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor a b c).a)
    (hgs : (envelopeFor a b c).g∣s) :
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) := by
  let L := a+b-2
  let e := envelopeFor a b c
  let t := c-L
  have aux := hd
  unfold pairedShape at aux
  simp only [decide_eq_true_eq] at aux
  have hc : L<c := aux.2.2.2.2.1
  have ht : t+6≤L := aux.2.2.2.2.2.1
  have hm : t∈List.range L := List.mem_range.mpr (by omega)
  have he : L+t=c := by dsimp only [t]; omega
  have hh := hw
  change ((List.range L).all (fun t' => shapeScalarChecks a b (L+t')) &&
    (compressDemand (widthDemands a b)).all (demandAccepted (indexedReceipt receiptBins)))=true at hh
  simp only [Bool.and_eq_true] at hh
  have hscl := List.all_eq_true.mp hh.1 t hm
  rw [he] at hscl
  have hscalar : 0<e.a ∧ 0<e.g ∧ e.g∣e.a ∧ e.g∣e.r ∧ 0≤e.N := by
    simpa only [shapeScalarChecks,if_pos hd,decide_eq_true_eq] using hscl
  have hdem (q : DemandBox)
      (hq : q∈endpointDemands e.a e.r e.m e.d e.k e.N e.A e.B e.C e.shift e.g) :
      demandAccepted (indexedReceipt receiptBins) q=true := by
    apply demandAccepted_of_grouped hh.2
    apply List.mem_flatMap.mpr
    refine ⟨t,hm,?_⟩
    change q∈shapeDemands a b (L+t)
    rw [he]
    unfold shapeDemands
    rw [if_pos hd]
    exact hq
  have hcheck :=
    checkAdjacent_of_demands e.a e.r e.m e.d e.k e.N e.A e.B e.C e.shift e.g
      (indexedReceipt receiptBins) hdem
  exact phase_target_of_adjacent_check _ _ _ _ _ _ _ _ _ _ _ _ _ hscalar.1
    hscalar.2.1 hscalar.2.2.1 hscalar.2.2.2.1 hs hgs hscalar.2.2.2.2
    (indexedReceipt_checked receiptBins) hcheck

#print axioms checkAdjacent_of_demands
#print axioms grouped_width_mass
end RectangularH3.Centered.ResidueGridAudit
