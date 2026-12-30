import FAV24SymbolicChartData2039
import FAV24UniformPacketRates2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)

def alpha (N : ℕ) (u : Fin r) : ℕ :=
  localAlpha2039 N (D.localQ u) (D.localK u) (D.localPos u).val
def beta (N P : ℕ) (u : Fin r) : ℕ :=
  localBeta2039 N P (D.localQ u) (D.localK u) (D.localPos u).val

def direction (u : Fin r) : Fin a :=
  if (if (D.localPos u).val<D.localK u then
      decide ((D.localPos u).val<D.d (D.owner u)) &&
        (D.bits (D.owner u) (D.groupPos u).1).testBit (D.localPos u).val
    else (D.bits (D.owner u) (D.groupPos u).1).testBit
      (D.d (D.owner u)+((D.localPos u).val-D.localK u))) then
    D.sendB (D.owner u) (D.groupPos u).1 else D.sendA (D.owner u) (D.groupPos u).1

def destBit (p : D.Transfer) : ℕ :=
  if (D.localPos p.1).val<D.localK p.1 then min p.2.val (D.localPos p.1).val
  else D.d (D.owner p.1)+min p.2.val ((D.localPos p.1).val-D.localK p.1)

def dest (p : D.Transfer) : Fin a :=
  if (D.bits (D.owner p.1) (D.groupPos p.1).1).testBit (D.destBit p) then
    D.sendB (D.owner p.1) (D.groupPos p.1).1 else D.sendA (D.owner p.1) (D.groupPos p.1).1

def transferKind (p : D.Transfer) : Bool :=
  (D.partitions (D.owner p.1)).kind (D.groupPos p.1).1 (D.groupPos p.1).2 p.2
def sign (p : D.Transfer) : ℤ := if D.transferKind p then 1 else -1

theorem signNZ (p : D.Transfer) : D.sign p≠0 := by
  unfold sign
  split <;> decide

theorem directionAway (u : Fin r) :
    D.direction u≠D.owner u ∧ D.direction u≠D.next (D.owner u) := by
  unfold direction
  split <;> split
  all_goals first | exact D.awayB _ _ | exact D.awayA _ _

theorem destAway (p : D.Transfer) :
    D.dest p≠D.owner p.1 ∧ D.dest p≠D.next (D.owner p.1) := by
  unfold dest
  split
  · exact D.awayB _ _
  · exact D.awayA _ _

/-- Literal local rate and destination functions, on one and the same
actual group coordinate system. These are used to verify all rate signs
uniformly; no per-format physical matrix need be scanned. -/
def localDir (i : Fin a) (g : Fin (D.ng i)) (j : ℕ) : Fin a :=
  if (if j<(D.partitions i).k g then
      decide (j<D.d i) && (D.bits i g).testBit j
    else (D.bits i g).testBit (D.d i+(j-(D.partitions i).k g))) then
    D.sendB i g else D.sendA i g

def localDest (i : Fin a) (g : Fin (D.ng i)) (u : Fin ((D.partitions i).k g+(D.partitions i).q g))
    (w : Fin (D.d i)) : Fin a :=
  if (D.bits i g).testBit (if u.val<(D.partitions i).k g then min w.val u.val
    else D.d i+min w.val (u.val-(D.partitions i).k g)) then D.sendB i g else D.sendA i g

theorem localK_mark (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) :
    D.localK (D.groupMark i g u)=(D.partitions i).k g := by
  exact congrArg (fun h:D.Group=>(D.partitions h.1).k h.2) (D.group_mark i g u)

theorem localQ_mark (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) :
    D.localQ (D.groupMark i g u)=(D.partitions i).q g := by
  exact congrArg (fun h:D.Group=>(D.partitions h.1).q h.2) (D.group_mark i g u)

theorem alpha_mark (N : ℕ) (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) :
    D.alpha N (D.groupMark i g u)=localAlpha2039 N ((D.partitions i).q g) ((D.partitions i).k g) u.val := by
  unfold alpha
  rw [D.localPos_mark_val,D.localQ_mark,D.localK_mark]

theorem beta_mark (N P : ℕ) (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) :
    D.beta N P (D.groupMark i g u)=localBeta2039 N P ((D.partitions i).q g) ((D.partitions i).k g) u.val := by
  unfold beta
  rw [D.localPos_mark_val,D.localQ_mark,D.localK_mark]

theorem direction_mark (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) :
    D.direction (D.groupMark i g u)=D.localDir i g u.val := by
  change D.localDir (D.group (D.groupMark i g u)).1
    (D.group (D.groupMark i g u)).2 (D.localPos (D.groupMark i g u)).val=_
  rw [D.group_mark,D.localPos_mark_val]

theorem dest_local (p : D.Transfer) :
    D.dest p=D.localDest (D.owner p.1) (D.groupPos p.1).1 (D.localPos p.1) p.2 := rfl

theorem localMainDest (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g)) (w : Fin (D.d i)) :
    D.localDir i g (min (mainPick2039 (q:=(D.partitions i).q g) ((D.partitions i).fit g) u w).val u.val)=
      D.localDest i g (Fin.castLEEmb (show (D.partitions i).k g≤(D.partitions i).k g+(D.partitions i).q g by omega) u) w := by
  rw [mainPick_destination2039]
  have hd : min w.val u.val<D.d i := lt_of_le_of_lt (min_le_left _ _) w.isLt
  have hk : min w.val u.val<(D.partitions i).k g := lt_of_le_of_lt (min_le_right _ _) u.isLt
  unfold localDir localDest
  change (if (if min w.val u.val<(D.partitions i).k g then
      decide (min w.val u.val<D.d i) && (D.bits i g).testBit (min w.val u.val)
    else _) then _ else _) = if (D.bits i g).testBit
      (if u.val<(D.partitions i).k g then min w.val u.val else _) then _ else _
  simp [hk,hd,u.isLt]

theorem localEarlierTailDest (i : Fin a) (g : Fin (D.ng i))
    (h : Fin ((D.partitions i).q g)) (w : Fin (D.d i)) (early : w.val<h.val) :
    D.localDir i g (tailPick2039 ((D.partitions i).fit g) ((D.partitions i).tailFit g) h w).val=
      D.localDest i g ⟨(D.partitions i).k g+h.val,by have :=h.isLt;omega⟩ w := by
  rw [tailPick_earlier2039 _ _ _ _ early]
  unfold localDir localDest
  simp [show ¬(D.partitions i).k g+w.val<(D.partitions i).k g by omega,
    show ¬(D.partitions i).k g+h.val<(D.partitions i).k g by omega,
    min_eq_left early.le]

theorem localTerminalDest (i : Fin a) (g : Fin (D.ng i))
    (h : Fin ((D.partitions i).q g)) (w : Fin (D.d i)) (late : h.val≤w.val) :
    D.localDir i g ((D.partitions i).k g+h.val)=
      D.localDest i g ⟨(D.partitions i).k g+h.val,by have :=h.isLt;omega⟩ w := by
  unfold localDir localDest
  simp [show ¬(D.partitions i).k g+h.val<(D.partitions i).k g by omega,
    min_eq_right late]

noncomputable section
def vel (u : Fin r) (i : Fin a) : ℂ := if i=D.direction u then 1 else 0
def scaleA (N : ℕ) (p : D.Transfer) : ℕ := min (D.alpha N (D.source p)) (D.alpha N p.1)
def scaleB (N P : ℕ) (p : D.Transfer) : ℕ := min (D.beta N P (D.source p)) (D.beta N P p.1)

/-- Global separation of packet scale/center is available uniformly
for all finite variable-length formats. -/
theorem commonRates :
    ∃ N P : ℕ,0<N ∧ 0<P ∧
      (∀u:Fin r,D.localK u<N) ∧ (∀u:Fin r,D.localQ u<P) := by
  obtain ⟨N,hN,hk⟩ := chooseCommonScale2039 D.localK
  obtain ⟨P,hP,hq⟩ := chooseCommonScale2039 D.localQ
  exact ⟨N,P,hN,hP,hk,hq⟩

end
end OwnerSystem2039
#print axioms OwnerSystem2039.localMainDest
#print axioms OwnerSystem2039.localEarlierTailDest
#print axioms OwnerSystem2039.localTerminalDest
#print axioms OwnerSystem2039.commonRates
end RectangularH3.FA2039S
