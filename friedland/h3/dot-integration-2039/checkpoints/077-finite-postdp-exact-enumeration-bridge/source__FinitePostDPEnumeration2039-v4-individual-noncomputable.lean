import FiniteRankEnumeration2039
import FiniteDispatch2039
import FAFB_DP29SpecializeSelectedSymbolic2039

/-! SOURCE-ONLY exact finite enumeration/coverage bridge. It does not assert
    that any supplied witness table is complete, that an arithmetic survivor
    is a true residual, or that either finite port is now proved. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- The precise high-rank endpoint tests already present in literalFiniteWindow0031. -/
noncomputable def endpointTest2039 (x : RankRow2039) : Bool := decide
  (smallRankLow0225 x.a x.b x.r ≤ smallRankHigh0225 x.a x.b x.r ∧
   L x.a x.b + 5 ≤ smallRankHigh0225 x.a x.b x.r)

noncomputable def endpointRowsA2039 : List RankRow2039 := numericRowsA2039.filter endpointTest2039

noncomputable def endpointRowsB2039 : List RankRow2039 := numericRowsB2039.filter endpointTest2039

/-- A generator/table lookup is allowed to return NO witness or even a
    bad witness. Only the actual accepted DP29 checker on the literal
    rank-high width can eliminate a row. No table correctness axiom. -/
def DPWitnessLookup2039 := RankRow2039 → Option (Nat × Nat)

noncomputable def dpWitnessHit2039 (wit : DPWitnessLookup2039) (x : RankRow2039) : Bool :=
  match wit x with
  | none => false
  | some (k,w) => decide (13 ≤ x.a ∧ 2 ≤ k ∧ k ≤ 4) &&
      RectangularH3.V24Central.DP29.fast x.a x.b (smallRankHigh0225 x.a x.b x.r) k w

theorem dpWitnessHit_sound2039 (wit : DPWitnessLookup2039) (x : RankRow2039)
    (h : dpWitnessHit2039 wit x = true) :
    paidFB_DP29 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  unfold dpWitnessHit2039 at h
  cases hw : wit x with
  | none => simp [hw] at h
  | some z =>
      rcases z with ⟨k,w⟩
      simp only [hw, Bool.and_eq_true] at h
      obtain ⟨ha,hk,hk4⟩ := of_decide_eq_true h.1
      exact ⟨ha,k,w,hk,hk4,h.2⟩

/-- Candidate tables indexed by c rather than r can be reused without
    changing the mathematical row: the literal cHigh is passed to lookup. -/
noncomputable def dpLookupByHighWidth2039 (lookup : Nat → Nat → Nat → Option (Nat × Nat)) :
    DPWitnessLookup2039 := fun x => lookup x.a x.b (smallRankHigh0225 x.a x.b x.r)

/-- Residual arithmetic lists after deleting only actual verified DP hits
    found by the supplied lookup. No completeness assumption on lookup. -/
noncomputable def residualRowsA2039 (wit : DPWitnessLookup2039) : List RankRow2039 :=
  endpointRowsA2039.filter (fun x => !(dpWitnessHit2039 wit x))

noncomputable def residualRowsB2039 (wit : DPWitnessLookup2039) : List RankRow2039 :=
  endpointRowsB2039.filter (fun x => !(dpWitnessHit2039 wit x))

abbrev PostDPFA2039 : Scope := box1160 paidFB_DP29 PFA
abbrev PostDPFB2039 : Scope := box1160 paidFB_DP29 PFB

/-- Recover the actual FB-specific bounds from the literal accepted
    widthB1118 proof ancestry, rather than strengthening its disjunction
    without evidence. -/
theorem fb_width_postDP2039 {a b r : Nat} (h : PostDPFB2039 a b r) :
    25≤a ∧ a≤47 ∧ b<4*a ∧ b≤187 ∧ r≤5556 := by
  have base : beyond (Charge101.unmetBox Unified93.fb) a b r := h.1.1.1.1
  have p : Checked60.B a b r := base.1.1.1.1.1.1.1.1
  have q : Checked52.B a b r := p.1.1
  have z : Checked47.B a b r := q.1.1.1.1.1.1.1.1
  obtain ⟨ha,na,hb,cap,_⟩ := z.1.1
  exact ⟨ha,na,hb,cap,topB1118 base⟩

theorem mem_residualRowsA2039 (wit : DPWitnessLookup2039) {a b r : Nat}
    (p : PostDPFA2039 a b r) (w : literalFiniteWindow0031 a b r) :
    (⟨a,b,r⟩ : RankRow2039) ∈ residualRowsA2039 wit := by
  obtain ⟨ha,na,hb,cap⟩ := fa_width2039 p.1
  have area := area1118 w
  obtain ⟨_,ab,_,_,interval,_,seam,high⟩ := w
  have hm := mem_numericRowsA2039 ha na ab hb cap area high
  have he : (⟨a,b,r⟩ : RankRow2039) ∈ endpointRowsA2039 :=
    List.mem_filter.mpr ⟨hm,decide_eq_true ⟨interval,seam⟩⟩
  have hn : dpWitnessHit2039 wit ⟨a,b,r⟩ = false := by
    cases h : dpWitnessHit2039 wit ⟨a,b,r⟩ with
    | false => rfl
    | true => exact (p.2 (dpWitnessHit_sound2039 wit ⟨a,b,r⟩ h)).elim
  exact List.mem_filter.mpr ⟨he,by simp [hn]⟩

theorem mem_residualRowsB2039 (wit : DPWitnessLookup2039) {a b r : Nat}
    (p : PostDPFB2039 a b r) (w : literalFiniteWindow0031 a b r) :
    (⟨a,b,r⟩ : RankRow2039) ∈ residualRowsB2039 wit := by
  obtain ⟨ha,na,ratio,hb,cap⟩ := fb_width_postDP2039 p
  have area := area1118 w
  obtain ⟨_,ab,_,_,interval,_,seam,high⟩ := w
  have hm := mem_numericRowsB2039 ha na ab ratio hb cap area high
  have he : (⟨a,b,r⟩ : RankRow2039) ∈ endpointRowsB2039 :=
    List.mem_filter.mpr ⟨hm,decide_eq_true ⟨interval,seam⟩⟩
  have hn : dpWitnessHit2039 wit ⟨a,b,r⟩ = false := by
    cases h : dpWitnessHit2039 wit ⟨a,b,r⟩ with
    | false => rfl
    | true => exact (p.2 (dpWitnessHit_sound2039 wit ⟨a,b,r⟩ h)).elim
  exact List.mem_filter.mpr ⟨he,by simp [hn]⟩

/-- Every literal Box193 guard retained, specialized to a single row. -/
def ExactRowGuard2039 (B : Scope) (x : RankRow2039) : Prop :=
  B x.a x.b x.r ∧ literalFiniteWindow0031 x.a x.b x.r ∧ Q193 x.a x.b x.r ∧
  (Nat.gcd x.a x.r ≤ 2 → ¬mixedCollisionShortHit1225 x.a x.b (smallRankHigh0225 x.a x.b x.r)) ∧
  ¬rosterOneMarkedHit0031 x.a x.b (smallRankHigh0225 x.a x.b x.r) ∧
  ¬rosterEitherMarkedHit1007 x.a x.b (smallRankHigh0225 x.a x.b x.r) ∧
  ¬rosterAnyMarkLongHit1019 x.a x.b (smallRankHigh0225 x.a x.b x.r)

def ExactRowCover2039 (B P : Scope) (x : RankRow2039) : Prop :=
  ExactRowGuard2039 B x → P x.a x.b (smallRankHigh0225 x.a x.b x.r)

/-- A certified mathematical branch at the literal width. -/
theorem rowCovered_of_positive2039 {B P : Scope} {x : RankRow2039}
    (h : P x.a x.b (smallRankHigh0225 x.a x.b x.r)) : ExactRowCover2039 B P x :=
  fun _ => h

/-- A genuine excluded guard, not an alleged numeric candidate absence. -/
theorem rowCovered_of_excluded2039 {B P : Scope} {x : RankRow2039}
    (h : ¬ExactRowGuard2039 B x) : ExactRowCover2039 B P x :=
  fun q => (h q).elim

theorem rowCovered_of_oldScopeExcluded2039 {B P : Scope} {x : RankRow2039}
    (h : ¬B x.a x.b x.r) : ExactRowCover2039 B P x :=
  fun q => (h q.1).elim

/-- A packed/sharded arithmetic classification may provide a complete
    partition into certified excluded rows and certified positive rows.
    Both branch certificates remain exact mathematical obligations. -/
theorem coversRows_of_partition2039 {B P : Scope}
    {rows excluded paid : List RankRow2039}
    (partition : ∀ x ∈ rows, x ∈ excluded ∨ x ∈ paid)
    (excludedSound : ∀ x ∈ excluded, ¬ExactRowGuard2039 B x)
    (paidSound : ∀ x ∈ paid, P x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ∀ x ∈ rows, ExactRowCover2039 B P x := by
  intro x hx
  rcases partition x hx with he|hp
  · exact rowCovered_of_excluded2039 (excludedSound x he)
  · exact rowCovered_of_positive2039 (paidSound x hp)

/-- Actual complete enumeration obligation is now finite list membership.
    This does NOT supply the per-row proof argument. -/
theorem guardedCoverA_of_residualRows2039 (wit : DPWitnessLookup2039) (P : Scope)
    (cover : ∀ x ∈ residualRowsA2039 wit, ExactRowCover2039 PostDPFA2039 P x) :
    GuardedCover2039 PostDPFA2039 P := by
  intro a b r p w q mixed one either any
  exact cover ⟨a,b,r⟩ (mem_residualRowsA2039 wit p w) ⟨p,w,q,mixed,one,either,any⟩

theorem guardedCoverB_of_residualRows2039 (wit : DPWitnessLookup2039) (P : Scope)
    (cover : ∀ x ∈ residualRowsB2039 wit, ExactRowCover2039 PostDPFB2039 P x) :
    GuardedCover2039 PostDPFB2039 P := by
  intro a b r p w q mixed one either any
  exact cover ⟨a,b,r⟩ (mem_residualRowsB2039 wit p w) ⟨p,w,q,mixed,one,either,any⟩

/-- Exact final finite target only once every remaining row has a proved
    coverage certificate in its own branch. The cut did not prove these. -/
theorem finite1275_of_residualRows2039 (witA witB : DPWitnessLookup2039)
    (PA PB : Scope) (soundA : valid1160 PA) (soundB : valid1160 PB)
    (coverA : ∀ x ∈ residualRowsA2039 witA, ExactRowCover2039 PostDPFA2039 PA x)
    (coverB : ∀ x ∈ residualRowsB2039 witB, ExactRowCover2039 PostDPFB2039 PB x) :
    finite1275 := by
  apply trimFinite1275_BothDP29.mpr
  exact ⟨box193_of_cover2039 soundA (guardedCoverA_of_residualRows2039 witA PA coverA),
    box193_of_cover2039 soundB (guardedCoverB_of_residualRows2039 witB PB coverB)⟩

#print axioms dpWitnessHit_sound2039
#print axioms fb_width_postDP2039
#print axioms mem_residualRowsA2039
#print axioms mem_residualRowsB2039
#print axioms guardedCoverA_of_residualRows2039
#print axioms guardedCoverB_of_residualRows2039
#print axioms finite1275_of_residualRows2039
end RectangularH3.DotFiniteNarrow2039
