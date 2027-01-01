import BoxAA1315
import ClaudeR1315
import JoinedClaudeC
import JoinedClaudeD
import BoxAA1317
import BlockZSeven
import SmallV89
import GeminiLargeA12Core
import GeminiF2Core
import GeminiSmallBCore
import GeminiRest5Core
import GeminiThm74Core
import GeminiThm74AlgCore
import U2Arithmetic19
import U2Supply19


/- ClaudeR1325 -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- R reduced to `after1324 S` with no hypothesis: g01 is now proven
(ClaudeG01, transferred in JoinedClaudeB). -/
theorem r1324closed : secondPort1113 (after1267 S) ↔ secondPort1113 (after1324 S) :=
  r1324 g01

/-- Ranges already proven in the U2 package but not yet removed from the
scope: V24 §§7.54–7.55 (StarAA1321, MiddleAA1311, WidthAA1312,
HeightAA1316, SharedBB, BoxAA1317, BlockZSeven), ThirdV.third57 and
SmallWClipped.integrated.  Here `E = deficit a b c`, `d = E - L a b`. -/
def band1325 (a b c:ℕ) : Prop :=
  L a b<c ∧
  ((a=5 ∧ 98≤b ∧ deficit a b c<(deficit a b c-L a b)*(deficit a b c-L a b) ∧
      5*(deficit a b c-L a b)≤4*b+8) ∨
   (a=6 ∧ 71≤b ∧ deficit a b c<(deficit a b c-L a b)*(deficit a b c-L a b) ∧
      deficit a b c-L a b≤b+2) ∨
   (a=6 ∧ 501≤b ∧ 15≤deficit a b c-L a b ∧ 20*(deficit a b c-L a b)≤21*L a b) ∨
   (a=6 ∧ 25000≤b ∧ 15≤deficit a b c-L a b ∧ 10000*deficit a b c≤21688*L a b) ∨
   (a=7 ∧ 96≤b ∧ deficit a b c<(deficit a b c-L a b)*(deficit a b c-L a b) ∧
      deficit a b c-L a b≤b+3) ∨
   (a=7 ∧ 501≤b ∧ L a b≤deficit a b c-L a b+1 ∧ 50*deficit a b c≤129*b) ∨
   (8≤a ∧ 57≤b ∧ L a b≤3*(deficit a b c-L a b) ∧ 4*(deficit a b c-L a b)≤5*L a b ∧
      deficit a b c≤3*b) ∨
   (12≤a ∧ 57≤b ∧ L a b≤3*(deficit a b c-L a b) ∧ deficit a b c≤3*b) ∨
   (8≤a ∧ a≤11 ∧ 57≤b ∧ 4*L a b≤3*deficit a b c ∧ deficit a b c≤3*b ∧
      (a=8 → 3*deficit a b c≤a*b)))

theorem grid1325 {a b c:ℕ} (st:Strict a b c) (h:band1325 a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨edge,h⟩:=h
  have L6:6≤L a b:=by have:=st.1; unfold L; omega
  rcases h with ⟨rfl,hb,sq,hi⟩|⟨rfl,hb,sq,hi⟩|⟨rfl,hb,lo,hi⟩|⟨rfl,hb,lo,hi⟩|
      ⟨rfl,hb,sq,hi⟩|⟨rfl,hb,lo,hi⟩|⟨ha,hb,lo,hi,cap⟩|⟨ha,hb,lo,cap⟩|⟨ha,aa,hb,lo,cap,e8⟩
  · have dp:0<deficit 5 b c-L 5 b:=by
      rcases Nat.eq_zero_or_pos (deficit 5 b c-L 5 b) with z|z
      · rw [z] at sq; omega
      exact z
    exact SmallW.Raw.five98 st (Nat.add_sub_of_le (by omega)).symm hb (.inr (.inr sq)) hi
  · have dp:0<deficit 6 b c-L 6 b:=by
      rcases Nat.eq_zero_or_pos (deficit 6 b c-L 6 b) with z|z
      · rw [z] at sq; omega
      exact z
    exact SmallW.Raw.sixMiddle st (Nat.add_sub_of_le (by omega)).symm sq hb hi
  · exact SmallW.Raw.sixComplete55 st (Nat.add_sub_of_le (by omega)).symm hb lo hi
  · have eq:deficit 6 b c=L 6 b+(deficit 6 b c-L 6 b):=(Nat.add_sub_of_le (by omega)).symm
    by_cases w:20*(deficit 6 b c-L 6 b)≤21*L 6 b
    · exact SmallW.Raw.sixComplete55 st eq (by omega) lo w
    exact SmallW.Raw.sixLarge1316 st hb eq lo hi
  · have dp:0<deficit 7 b c-L 7 b:=by
      rcases Nat.eq_zero_or_pos (deficit 7 b c-L 7 b) with z|z
      · rw [z] at sq; omega
      exact z
    exact SmallW.Raw.sevenMiddle st (Nat.add_sub_of_le (by omega)).symm sq hb hi
  · have eq:deficit 7 b c=L 7 b+(deficit 7 b c-L 7 b):=(Nat.add_sub_of_le (by omega)).symm
    by_cases x:3*(deficit 7 b c-L 7 b)<4*L 7 b
    · exact SmallW.Raw.SharedBB.allSevenExtra st hb eq lo x
    have line:L 7 b=b+5:=by unfold L;omega
    exact BlockZ.sevenZ st (by omega) edge (by omega) hi
  · exact Reduction980.upper55U2 st ha hb edge (Nat.add_sub_of_le (by omega)).symm lo hi cap
  · exact ThirdV.third57 st ha hb edge (Nat.add_sub_of_le (by omega)).symm cap lo
  · exact SmallWClipped.integrated st ha aa hb edge lo cap e8

def after1325 (S:Scope) : Scope := rest1160 band1325 (after1324 S)

/-- R is equivalent to the port on `after1325 S`, with no hypothesis. -/
theorem r1325 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1325 S) :=
  r1324closed.trans (portRest (fun st p _=>grid1325 st p))

#print axioms r1324closed
#print axioms grid1325
#print axioms r1325
end RectangularH3.ClaudeU2

/- ClaudeR1326 -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Remove every format closed by an existing model supplier together with
ratio1063 or flex1084 (`gridModel`, ClaudeBandModel, transferred in
JoinedClaudeD).  The band is existential and holds for all b. -/
def after1326 (S:Scope) : Scope := rest1160 bandModel (after1325 S)

/-- R is equivalent to the port on `after1326 S`, with no hypothesis. -/
theorem r1326 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1326 S) :=
  r1325.trans (portRest (fun st p _=>gridModel st p))

#print axioms r1326
end RectangularH3.ClaudeU2

/- U2Scope -/

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
open GeminiU2
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

abbrev S : Scope := U2Sector40.trim1112
  (tail1098 U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094)
abbrev P : Scope := after1267 S
abbrev U2 : Prop := secondPort1113 P
variable {a b c d : ℕ}

theorem firstFacts (h : P a b c) :
    S a b c ∧ 5 ≤ a ∧ ¬usableStrongZ a b c ∧ ¬ready1241 a b c ∧ ¬paid1127 a b c := by
  have str : afterStrongZ S a b c := h.1.1
  have t : after1241 S a b c := str.1.1
  have v : before1241 S a b c := t.1.1
  have w : thin1127 (narrow1117 S) a b c := v.1.1
  exact ⟨w.1.1, v.2, str.1.2, t.2, w.2⟩

theorem fromS (h : S a b c) :
    deficit a b c < (deficit a b c - L a b) * (deficit a b c - L a b) ∧
    bounds986 a b c ∧ ¬ Upper.Ridge.FC.paid985 a b c ∧ U2Sector40.residual40 a b c := by
  have w : tail1075 U2Sector40.region1086 a b c := h.1.1.1.1.1
  have t : base1030 a b c := w.1.1.1
  have u : thin (Charge101.unmet Unified93.second) a b c := t.1.1.1.1.1
  have y : Checked49.two a b c := u.1.1.1.1.1.1.1
  have z : Checked43.second a b c := y.1.1.1.1.1
  have x : Checked41.second a b c := z.1.1.1.1
  exact ⟨w.2.1, u.2.1, u.2.2, x.2⟩

theorem volume (st : Strict a b c) (he : deficit a b c = L a b + d) :
    expected a b c + deficit a b c = a*b ∧ c * deficit a b c ≤ expected a b c * L a b := by
  have v := Reduction980.volume (c:=c) st.first st.ordered₁
    (by have := st.first; unfold L at he; omega)
  exact ⟨v.1,v.2.1⟩

theorem corr {E r l : ℕ} (h : Core.Corr715 a b E r d l) :
    ThirdV.Corr715 a b E r d l := by
  unfold ThirdV.Corr715 ThirdV.K715
  simp only [Nat.ceilDiv_eq_add_pred_div]
  exact h

theorem facts (h : P a b c) :
    let d := deficit a b c - L a b
    2 ≤ d ∧ deficit a b c = L a b + d ∧ deficit a b c < d*d ∧
    Core.Bounds986 a b d (L a b) ∧ ¬ Core.Corr715 a b (deficit a b c) (expected a b c) d (L a b) := by
  obtain ⟨s, -, -, nr, -⟩ := firstFacts h
  obtain ⟨sq, hb, -, hr⟩ := fromS s
  have dd : 2 ≤ deficit a b c - L a b := hr.1
  exact ⟨dd, by omega, sq, hb, fun q => nr ⟨by omega, corr q⟩⟩

theorem no9to11 (st : Strict a b c) (h : P a b c) (hc : deficit a b c ≤ 3*b)
    (ha : 9 ≤ a) (ha' : a ≤ 11) (hb : 70 ≤ b) : False := by
  obtain ⟨_, eq, sq, _, nr⟩ := facts h
  have hi : 3 * (deficit a b c - L a b) < L a b := by
    by_contra! le
    apply (firstFacts h).2.2.1
    exact .inl (.inr (.inr (.inr (.inr ⟨by omega,ha',hc,.inr ⟨by omega,by omega,by omega⟩⟩))))
  exact nr (Rest5Core.corr715_a9_11_ge70 ha ha' hb (by unfold L; omega)
    eq (volume st eq).1 hi sq)

theorem eight (st : Strict 8 b c) (h : P 8 b c) (hc : deficit 8 b c ≤ 3*b)
    (hb : 90 ≤ b) :
    650*b < 231 * deficit 8 b c ∧ 325*c < 599*L 8 b ∧ ¬ EightZ.payment b c := by
  obtain ⟨_, eq, sq, _, nr⟩ := facts h
  have nz := (firstFacts h).2.2.1
  have hi : L 8 b ≤ 4 * (deficit 8 b c - L 8 b) := by
    by_contra! low
    exact nr (Rest5Core.corr715_a8_ge90 hb (by unfold L; omega) eq (volume st eq).1 low sq)
  have x : 14*b < 5 * deficit 8 b c := by
    by_contra! lo
    exact nz (.inl (.inr (.inr (.inr (.inr ⟨by decide,by decide,hc,
      .inl ⟨hb,hi,fun _ => lo⟩⟩)))))
  have no : ¬pay8Z b c := fun p => nz (.inl (.inr (.inr (.inr (.inl ⟨rfl,p⟩)))))
  have w : ¬(231 * deficit 8 b c ≤ 650*b ∨ EightZ.payment b c) :=
    fun v => no (.inl ⟨by omega,x,hc,v⟩)
  exact ⟨lt_of_not_ge (fun z => w (.inl z)), lt_of_not_ge (fun z => no (.inr ⟨hb,hi,z⟩)),
    fun z => w (.inr z)⟩


theorem subthird (h : P a b c) (hc : deficit a b c ≤ 3*b)
    (ha : 12 ≤ a) (hb : 70 ≤ b) : 3*(deficit a b c - L a b) < L a b := by
  by_contra! le
  exact (firstFacts h).2.2.2.2 (.inl ⟨ha,hc,.inl ⟨by omega,le⟩⟩)

def Excess (a b c : ℕ) : Prop :=
  let d := deficit a b c - L a b
  Thm74Core.StrictVariableExcess b c (deficit a b c) (expected a b c) d (L a b)
    (F2Core.K74 a b (deficit a b c) d) (F2Core.H74 a b d)

theorem estimate (st : Strict a b c) (h : P a b c) (hc : deficit a b c ≤ 3*b)
    (ha : 12 ≤ a) (hb : 70 ≤ b) :
    let d := deficit a b c - L a b
    b < 3500 ∧ (501 ≤ b → 2*b < 3*a) ∧ 5*b ≤ 16*a ∧ 2 ≤ d ∧ d ≤ b-2 ∧
    Thm74Core.Thm74Inequality b c (deficit a b c) (expected a b c) d (L a b)
      (F2Core.K74 a b (deficit a b c) d) ∧ Excess a b c := by
  obtain ⟨hd,eq,sq,bd,nr⟩ := facts h
  have hr := (fromS (firstFacts h).1).2.2.2
  have hl : L a b + 2 = a + b := by unfold L; omega
  obtain ⟨vol,cost⟩ := volume st eq
  have hi (big : 111 ≤ b) : 10 * (deficit a b c - L a b) < 3 * L a b := by
    by_contra! le
    exact (firstFacts h).2.2.2.2 (.inl ⟨ha,hc,.inr ⟨big,le⟩⟩)
  obtain ⟨bound,ratio,asp,db,ineq,ex⟩ :=
    arithmetic ha st.ordered₁ hb hl eq vol cost hd sq (subthird h hc ha hb) hi bd hr.2.2.2.1 nr
  exact ⟨bound,ratio,asp,hd,db,ineq,ex _⟩

#print axioms no9to11
#print axioms eight
#print axioms estimate
end RectangularH3.U2Jan

/- U2Marks -/

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
variable {a b c d e l m j r : ℕ}

/-- The scalar version is definitionally the actual Hall test. -/
theorem hall_iff : Hall19.Feasible a b e j ↔ Bank29.Feasible a b e j := Iff.rfl

/-- The near-square large box has a direct witness except in the
    narrow interval 1 ≤ d - floor(E/d) ≤ 6. This uses no geometric transfer. -/
theorem accept (st : Strict a b c) (hb : 501 ≤ b) (big : 2*b < 3*a)
    (he : deficit a b c = L a b + d) (small : 15*d < L a b)
    (gap : deficit a b c / d + 7 ≤ d) : Bank29.by89 a b c := by
  have dp : 0 < d := Nat.lt_of_lt_of_le (show 0 < 7 by decide) (Nat.le_trans (Nat.le_add_left 7 (deficit a b c/d)) gap)
  have ab := st.ordered₁
  have hl : L a b + 2 = a+b := by unfold L; omega
  obtain ⟨sum,cost,vol⟩ := Reduction980.volume (c:=c) st.first ab (by omega)
  obtain ⟨j,_,hj,ja,jb,fit,ec,le,room,mass,rm,pr,sh⟩ :=
    funded ab big hb hl he small sum vol gap
  refine ⟨j,by omega,ja,hall_iff.mp fit,.inr ?_⟩
  refine ⟨show 3 ≤ j+1 by omega,show j+1 ≤ a by omega,show 2*((j+1)-1) ≤ b by omega,
    ec,le,room,mass,?_⟩
  intro i
  exact SmallV89.cut723 (k:=j+1) (by omega) ec (by omega : 0 < d) he cost jb (by omega) rm pr sh i.isLt

theorem gridMarked (st : Strict a b c) (hb : 501 ≤ b) (big : 2*b < 3*a)
    (he : deficit a b c = L a b + d) (small : 15*d < L a b)
    (gap : deficit a b c / d + 7 ≤ d) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨_,ok⟩ := accept st hb big he small gap
  exact Bank29.apply89 st ok

theorem narrow (st : Strict a b c) (h : P a b c) (hc : deficit a b c ≤ 3*b)
    (ha : 12 ≤ a) (hb : 501 ≤ b) :
    let d := deficit a b c - L a b
    b < 3500 ∧ 2*b < 3*a ∧ 15*d < L a b ∧
    deficit a b c/d < d ∧ d ≤ deficit a b c/d+6 := by
  obtain ⟨bnd,ratio,_⟩ := estimate st h hc ha (by omega)
  have big := ratio hb
  obtain ⟨hd,eq,sq,bd,_⟩ := facts h
  let d := deficit a b c - L a b
  have sm : 15*d < L a b := bd 17 (by decide) (by omega) (by omega)
  have no := (fromS (firstFacts h).1).2.2.1
  refine ⟨bnd,big,sm,(Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr sq,?_⟩
  by_contra! gap
  exact no (.inr (accept st hb big eq sm (by omega)))

#print axioms hall_iff
#print axioms accept
#print axioms gridMarked
#print axioms narrow
end RectangularH3.U2Jan

/- U2Bridge -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 60000
variable {a b c : ℕ}

abbrev base : Scope := ClaudeU2.after1326 S

theorem project (h : base a b c) : P a b c := h.1.1.1.1.1.1

/-- The stage 13 central predicate, with no assertion about its sufficiency. -/
def central (a b c : ℕ) : Prop :=
  5 ≤ a ∧ a ≤ 8 ∧ 41 ≤ b ∧ L a b + 5 ≤ c ∧ c + 6 ≤ 2 * L a b ∧ deficit a b c ≤ 3 * b ∧
    (L a b + b ≤ deficit a b c ∨ (a = 5 ∧ 4 * b + 8 < 5 * (deficit a b c - L a b)))

theorem edgeUpper (st : Strict a b c) (h : P a b c) (hc : deficit a b c ≤ 3*b)
    (endpt : 2*L a b < c+6) : 3*deficit a b c ≤ a*b + 15 := by
  obtain ⟨_,eq,_,_,_⟩ := facts h
  obtain ⟨sum,cost⟩ := volume st eq
  have ha := st.first
  have hl : b ≤ L a b := by unfold L; omega
  have pos : 0 < L a b := by unfold L; omega
  apply Nat.le_of_mul_le_mul_right _ pos
  have m := Nat.mul_le_mul_right (deficit a b c) (show 2*L a b ≤ c+5 by omega)
  nlinarith only [m,cost,congrArg (fun z => z*L a b) sum,hl,hc]

def sevenEdge (a b c : ℕ) : Prop :=
  a=7 ∧ 96≤b ∧ b≤500 ∧ 2*L a b < c+6 ∧
    2*b+9 ≤ deficit a b c ∧
    (deficit a b c ≤ 2*b+15 ∨
      (b ≤ 299 ∧ 7*b < 3*deficit a b c ∧ 3*deficit a b c ≤ 7*b+15))

theorem low (st : Strict a b c) (h : base a b c) (hc : deficit a b c ≤ 3*b)
    (edge : L a b+5 ≤ c) (ha : a ≤ 8) :
    ((a=5 ∧ b≤97) ∨ (a=6 ∧ b≤70) ∨ (a=7 ∧ b≤95) ∨ (a=8 ∧ b≤89)) ∨
    central a b c ∨ sevenEdge a b c := by
  have hp := project h
  have first := (firstFacts hp).2.1
  obtain ⟨_,eq,sq,_,_⟩ := facts hp
  have old : after1315 S a b c := h.1.1.1
  have out := outside1315 old eq sq
  have hl : L a b + 2 = a+b := by unfold L; omega
  rcases (show a=5 ∨ a=6 ∨ a=7 ∨ a=8 by omega) with rfl|rfl|rfl|rfl
  · by_cases hb : 98 ≤ b
    · have gt : 4*b+8 < 5*(deficit 5 b c - L 5 b) := by
        by_contra! le
        exact h.1.2 ⟨by omega,.inl ⟨rfl,hb,sq,le⟩⟩
      refine .inr (.inl ⟨first,ha,by omega,edge,?_,hc,.inr ⟨rfl,gt⟩⟩)
      by_contra! endpt
      have := edgeUpper st hp hc endpt
      omega
    exact .inl (.inl ⟨rfl,by omega⟩)
  · by_cases hb : 71 ≤ b
    · have gt := (out.2.1 rfl hb).1
      refine .inr (.inl ⟨first,ha,by omega,edge,?_,hc,.inl (by omega)⟩)
      by_contra! endpt
      have := edgeUpper st hp hc endpt
      omega
    exact .inl (.inr (.inl ⟨rfl,by omega⟩))
  · by_cases hb : 96 ≤ b
    · obtain ⟨gt,more⟩ := out.2.2 rfl hb
      by_cases cut : c+6 ≤ 2*L 7 b
      · exact .inr (.inl ⟨first,ha,by omega,edge,cut,hc,.inl (by omega)⟩)
      have bound := edgeUpper st hp hc (by omega)
      have hi : b ≤ 500 := by by_contra! big; have := more (by omega); omega
      refine .inr (.inr ⟨rfl,hb,hi,by omega,by omega,?_⟩)
      have no : ¬ pay7Z b c := fun z =>
        (firstFacts hp).2.2.1 (.inl (.inr (.inr (.inl ⟨rfl,z⟩))))
      by_cases top : 2*b+16 ≤ deficit 7 b c
      · refine .inr ⟨?_,?_,bound⟩
        · by_contra! big
          exact no (.inl ⟨top,.inl ⟨by omega,.inr (.inr (by omega))⟩⟩)
        · by_contra! le
          exact no (.inl ⟨top,.inr ⟨by omega,le⟩⟩)
      exact .inl (by omega)
    exact .inl (.inr (.inr (.inl ⟨rfl,by omega⟩)))
  · by_cases hb : 90 ≤ b
    · obtain ⟨lo,lt,_⟩ := eight st hp hc hb
      exact .inr (.inl ⟨first,ha,by omega,edge,by omega,hc,.inl (by omega)⟩)
    exact .inl (.inr (.inr (.inr ⟨rfl,by omega⟩)))

def short (a b _c : ℕ) : Prop :=
  (a=5 ∧ b≤97) ∨ (a=6 ∧ b≤70) ∨ (a=7 ∧ b≤95) ∨ (a=8 ∧ b≤89) ∨ (9≤a ∧ b≤69)

def diagonal (a b c : ℕ) : Prop :=
  let d := deficit a b c - L a b
  12 ≤ a ∧ 70 ≤ b ∧ 5*b ≤ 16*a ∧ 2 ≤ d ∧ d ≤ b-2 ∧ 3*d < L a b ∧
    Excess a b c ∧ (b ≤ 500 ∨ (501 ≤ b ∧ b ≤ 3499 ∧ 2*b < 3*a ∧
      15*d < L a b ∧ deficit a b c/d < d ∧ d ≤ deficit a b c/d+6))

theorem splitBase (st : Strict a b c) (h : base a b c) (hc : deficit a b c ≤ 3*b)
    (edge : L a b+5 ≤ c) :
    short a b c ∨ central a b c ∨ sevenEdge a b c ∨ diagonal a b c := by
  have hp := project h
  by_cases ha : a ≤ 8
  · rcases low st h hc edge ha with x|y|z
    · left; unfold short; tauto
    · exact .inr (.inl y)
    exact .inr (.inr (.inl z))
  by_cases hb : 70 ≤ b
  · have big : 12 ≤ a := by
      by_contra! sm
      exact no9to11 st hp hc (by omega) (by omega) hb
    obtain ⟨_,_,asp,hd,db,_,ex⟩ := estimate st hp hc big hb
    refine .inr (.inr (.inr ⟨big,hb,asp,hd,db,
      subthird hp hc big hb,ex,?_⟩))
    by_cases wide : 501 ≤ b
    · obtain ⟨bound,ratio,small,lt,le⟩ := narrow st hp hc big wide
      exact .inr ⟨wide,by omega,ratio,small,lt,le⟩
    exact .inl (by omega)
  left; unfold short; omega

def onBand (T B : Scope) : Scope := fun a b c => T a b c ∧ B a b c

theorem decompose {T : Scope} (sub : ∀ {a b c}, T a b c → base a b c) :
    secondPort1113 T ↔
      secondPort1113 (onBand T short) ∧ secondPort1113 (onBand T central) ∧
      secondPort1113 (onBand T sevenEdge) ∧ secondPort1113 (onBand T diagonal) := by
  have mono (hh : secondPort1113 T) (X : Scope) : secondPort1113 (onBand T X) :=
    fun st g => hh st ⟨g.1.1,g.2⟩
  constructor
  · exact fun hh => ⟨mono hh _,mono hh _,mono hh _,mono hh _⟩
  rintro ⟨s,t,u,v⟩ a b c st g cap edge
  rcases splitBase st (sub g.1) cap edge with x|x|x|x
  · exact s st ⟨⟨g.1,x⟩,g.2⟩ cap edge
  · exact t st ⟨⟨g.1,x⟩,g.2⟩ cap edge
  · exact u st ⟨⟨g.1,x⟩,g.2⟩ cap edge
  exact v st ⟨⟨g.1,x⟩,g.2⟩ cap edge

/-- Original U2, without any other H3 input. -/
theorem u2_iff :
    secondPort1113 (after1267 S) ↔
      secondPort1113 (onBand base short) ∧ secondPort1113 (onBand base central) ∧
      secondPort1113 (onBand base sevenEdge) ∧ secondPort1113 (onBand base diagonal) :=
  ClaudeU2.r1326.trans (decompose (fun h => h))

#print axioms edgeUpper
#print axioms low
#print axioms splitBase
#print axioms u2_iff
end RectangularH3.U2Jan
