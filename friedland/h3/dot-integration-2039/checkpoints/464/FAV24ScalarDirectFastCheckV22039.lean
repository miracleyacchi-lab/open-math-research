import FAV24ScalarDirectTableV22039

open scoped BigOperators
namespace RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable

/-- Scalar inverse-seat data, independently checkable from the original
seat arrays. Each actual packet's A/B-side inverse maps seat→position;
a value outside its length is an unused-seat sentinel. No rank input. -/
structure InverseSeats where
  invA : Array (Array (Array ℕ))
  invB : Array (Array (Array ℕ))
  deriving Inhabited

def InverseSeats.read (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats)
    (g : Fin F.a) (h : (Row.raw T F).Group) (s : ℕ) : ℕ :=
  if (Row.raw T F).sendA h.1 h.2=g then
    ((V.invA[h.1.val]!)[h.2.val]!)[s]!
  else ((V.invB[h.1.val]!)[h.2.val]!)[s]!

/-- One exact per-packet weighted seat contribution, read in O(1)
positions instead of scanning every original packet mark. The explicit
seat equality protects even an arbitrary malformed inverse table. -/
def fastContribution (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats)
    (g : Fin F.a) (h : (Row.raw T F).Group) (s : ℕ) : ℕ :=
  let D:=Row.raw T F
  let j:=V.read T F g h s
  if hj:j<D.groupSize h then
    let u : Fin (D.groupSize h):=⟨j,hj⟩
    if Row.seatNat T F g h u=s then 1+D.arms g h u else 0
  else 0

/-- The exact original two checks collapse to the inverse read check:
it proves injectivity at each actual mark and lets every seat load be
computed without re-summing over all group positions. -/
theorem inverseSeatInj2039 (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats)
    (g : Fin F.a) (h : (Row.raw T F).Group)
    (inv : ∀u:Fin ((Row.raw T F).groupSize h),V.read T F g h (Row.seatNat T F g h u)=u.val) :
    Function.Injective (Row.seatNat T F g h) := by
  intro u v e
  apply Fin.ext
  exact (inv u).symm.trans ((congrArg (V.read T F g h) e).trans (inv v))

theorem fastContribution_eq2039 (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats)
    (g : Fin F.a) (h : (Row.raw T F).Group) (s : ℕ)
    (inv : ∀u:Fin ((Row.raw T F).groupSize h),V.read T F g h (Row.seatNat T F g h u)=u.val) :
    fastContribution T F V g h s=∑u:Fin ((Row.raw T F).groupSize h),
      if Row.seatNat T F g h u=s then 1+(Row.raw T F).arms g h u else 0 := by
  classical
  let D:=Row.raw T F
  by_cases hx:∃u:Fin (D.groupSize h),Row.seatNat T F g h u=s
  · obtain ⟨u,hu⟩ := hx
    have hinv : V.read T F g h s=u.val := hu ▸ inv u
    have hj : V.read T F g h s<D.groupSize h := by
      rw [hinv]
      exact u.isLt
    have he : (⟨V.read T F g h s,hj⟩ : Fin (D.groupSize h))=u := Fin.ext hinv
    unfold fastContribution
    change (if hj':V.read T F g h s<D.groupSize h then
      (if Row.seatNat T F g h ⟨V.read T F g h s,hj'⟩=s then
        1+D.arms g h ⟨V.read T F g h s,hj'⟩ else 0) else 0)=_
    rw [dif_pos hj,he,if_pos hu]
    symm
    rw [Finset.sum_eq_single u]
    · exact if_pos hu
    · intro v _ hn
      exact if_neg (fun hs=>hn ((inverseSeatInj2039 T F V g h inv) (hs.trans hu.symm)))
    · simp
  · have hs : ∀u:Fin (D.groupSize h),Row.seatNat T F g h u≠s := fun u e=>hx ⟨u,e⟩
    have hz : (∑u:Fin (D.groupSize h),if Row.seatNat T F g h u=s then 1+D.arms g h u else 0)=0 := by
      apply Finset.sum_eq_zero
      intro u _
      exact if_neg (hs u)
    rw [hz]
    unfold fastContribution
    change (if hj:V.read T F g h s<D.groupSize h then
      (if Row.seatNat T F g h ⟨V.read T F g h s,hj⟩=s then
        1+D.arms g h ⟨V.read T F g h s,hj⟩ else 0) else 0)=0
    split
    · rename_i hj
      exact if_neg (hs ⟨V.read T F g h s,hj⟩)
    · rfl

/-- Same exact original direct seat predicates, but inverse reads and
one contribution per active packet replace the quadratic injectivity
and nested per-seat scans. No old geometry/historical guard changed. -/
def Row.fastSeatsOK (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats) : Prop :=
  let D:=Row.raw T F
  ∀g:Fin F.a,
    D.M g+D.M (prev g)≤F.c ∧
    (∀i,D.K g≤D.M i) ∧
    (∀h:D.Active g,D.groupSize h.val≤D.ell F.c g) ∧
    (∀h:D.Active g,∀u,D.arms g h.val u≤F.maxArm[g.val]!) ∧
    (∀h:D.Active g,∀u,Row.seatNat T F g h.val u<D.ell F.c g) ∧
    (∀h:D.Active g,∀u,V.read T F g h.val (Row.seatNat T F g h.val u)=u.val) ∧
    (∀s:Fin (D.ell F.c g),(∑h:D.Active g,fastContribution T F V g h.val s.val)≤D.K g) ∧
    D.K g*D.ell F.c g≤F.r-D.M g-D.M (prev g)+∑h:D.Active g,∑u,D.arms g h.val u

def Row.fastValid (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats) : Prop :=
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧
    ∀j:Fin (Row.donor T F i).groups.size,
      let p:=Row.packet T F i j
      p.n=p.k+p.q ∧ p.seatA.size=p.n ∧ p.seatB.size=p.n) ∧
  (Row.raw T F).ownerOK ∧ Row.fastSeatsOK T F V

instance (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats) :
    Decidable (Row.fastSeatsOK T F V) := by unfold Row.fastSeatsOK;infer_instance
instance (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats) :
    Decidable (Row.fastValid T F V) := by unfold Row.fastValid;infer_instance

def Row.fastCheck (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats) : Bool :=
  decide (Row.fastValid T F V)

theorem Row.fastSeats_sound (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats)
    (h : Row.fastSeatsOK T F V) : Row.directSeatsOK T F := by
  intro g
  obtain ⟨fixed,sizes,fit,weight,seatBound,inv,load,enough⟩ := h g
  refine ⟨fixed,sizes,fit,weight,seatBound,?_,?_,enough⟩
  · intro p u v eq
    exact inverseSeatInj2039 T F V g p.val (inv p) eq
  · intro s
    have e : (∑p:(Row.raw T F).Active g,fastContribution T F V g p.val s.val)=
        ∑p:(Row.raw T F).Active g,∑u:Fin ((Row.raw T F).groupSize p.val),
          if Row.seatNat T F g p.val u=s.val then 1+(Row.raw T F).arms g p.val u else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact fastContribution_eq2039 T F V g p.val s.val (inv p)
    exact le_trans (le_of_eq e.symm) (load s)

/-- Fast scalar checker accepted only into the exact OLD direct valid
predicate consumed by the existing actual GridSpan producer. -/
theorem Row.fastCheck_sound (T : Array Donor) (F : ScalarPacketTable2039.Row) (V : InverseSeats)
    (ok : Row.fastCheck T F V=true) : Row.valid T F := by
  have h : Row.fastValid T F V := of_decide_eq_true ok
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,Row.fastSeats_sound T F V h.2.2.2.2⟩

#print axioms inverseSeatInj2039
#print axioms fastContribution_eq2039
#print axioms Row.fastSeats_sound
#print axioms Row.fastCheck_sound
end RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable
