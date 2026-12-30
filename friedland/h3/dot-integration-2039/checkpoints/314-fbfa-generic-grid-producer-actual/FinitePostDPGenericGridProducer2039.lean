import FinitePostDPGridPaidChecksOr2039

/-! SOURCE ONLY uniform glue for ANY actual arithmetic row schema T and
    actual physical GridSpan producer. No pure table or concrete geometry
    predicate is redefined. All `valid`, producer theorem and all_valid
    are explicit exact proof inputs. Only the literal a,b,r,cHigh key is
    checked; no false lookup or candidate membership proves a row. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

universe u

structure GridProducerKey2039 (T : Type u) where
  a : T → Nat
  b : T → Nat
  c : T → Nat
  r : T → Nat

def gridProducerKeyCheck2039 {T : Type u} (key : GridProducerKey2039 T)
    (x : RankRow2039) (F : T) : Bool :=
  decide (key.a F=x.a ∧ key.b F=x.b ∧ key.r F=x.r ∧
    key.c F=rankHighNumeric2039 x.a x.b x.r)

/-- Any original actual row producer can supply the accepted direct row
    cover at the exact original high endpoint, without a global valid1160
    premise or a claim of true Box193 membership. -/
theorem gridProducerRow_exactGrid2039 {T : Type u} {B : Scope} {x : RankRow2039}
    (key : GridProducerKey2039 T) (valid : T → Prop)
    (produce : ∀F,valid F→GridSpan (key.a F) (key.b F) (key.c F) (key.r F))
    (F : T) (hit : gridProducerKeyCheck2039 key x F=true) (ok : valid F) :
    ExactGridRowCover2039 B x := by
  change decide (key.a F=x.a ∧ key.b F=x.b ∧ key.r F=x.r ∧
    key.c F=rankHighNumeric2039 x.a x.b x.r)=true at hit
  obtain ⟨ha,hb,hr,hc⟩ := of_decide_eq_true hit
  have hg := produce F ok
  intro _guard
  simpa only [ha,hb,hr,hc,rankHighNumeric_eq2039] using hg

/-- A finite candidate may supply a row with separately proved actual
    executable validation. The check's soundness must prove the SAME
    original valid predicate that the original geometry producer expects. -/
def gridProducerLookupCheck2039 {T : Type u} (key : GridProducerKey2039 T)
    (lookup : RankRow2039 → Option T) (check : T → Bool) (x : RankRow2039) : Bool :=
  match lookup x with
  | none => false
  | some F => gridProducerKeyCheck2039 key x F && check F

theorem gridProducerLookup_sound2039 {T : Type u} {B : Scope}
    (key : GridProducerKey2039 T) (valid : T → Prop)
    (produce : ∀F,valid F→GridSpan (key.a F) (key.b F) (key.c F) (key.r F))
    (lookup : RankRow2039 → Option T) (check : T → Bool)
    (check_sound : ∀F,check F=true→valid F) :
    ∀x,gridProducerLookupCheck2039 key lookup check x=true→ExactGridRowCover2039 B x := by
  intro x hit
  cases h : lookup x with
  | none => simp [gridProducerLookupCheck2039,h] at hit
  | some F =>
    simp only [gridProducerLookupCheck2039,h] at hit
    obtain ⟨matched,ok⟩ := (Bool.and_eq_true _ _).mp hit
    exact gridProducerRow_exactGrid2039 key valid produce F matched (check_sound F ok)

/-- For an actually kernel-checked pure roster, validation is consumed ONCE
    as all_valid. Per-width certificate lookup only rechecks the literal
    key, not the full scalar/direct/colored data for every rank. -/
def gridProducerRosterCheck2039 {T : Type u} {n : Nat} (key : GridProducerKey2039 T)
    (rows : Fin n → T) (lookup : RankRow2039 → Option (Fin n)) (x : RankRow2039) : Bool :=
  match lookup x with
  | none => false
  | some i => gridProducerKeyCheck2039 key x (rows i)

theorem gridProducerRoster_sound2039 {T : Type u} {B : Scope} {n : Nat}
    (key : GridProducerKey2039 T) (valid : T → Prop)
    (produce : ∀F,valid F→GridSpan (key.a F) (key.b F) (key.c F) (key.r F))
    (rows : Fin n → T) (lookup : RankRow2039 → Option (Fin n))
    (all_valid : ∀i,valid (rows i)) :
    ∀x,gridProducerRosterCheck2039 key rows lookup x=true→ExactGridRowCover2039 B x := by
  intro x hit
  cases h : lookup x with
  | none => simp [gridProducerRosterCheck2039,h] at hit
  | some i =>
    simp only [gridProducerRosterCheck2039,h] at hit
    exact gridProducerRow_exactGrid2039 key valid produce (rows i) hit (all_valid i)

/-- The accepted paid OR accepts these proof records from different
    producers for the same exact B, including scalar, grouped, colored,
    direct, compact, or other actual original row schemas. -/
def gridProducerLookupPaidRecord2039 {T : Type u} {B : Scope}
    (key : GridProducerKey2039 T) (valid : T → Prop)
    (produce : ∀F,valid F→GridSpan (key.a F) (key.b F) (key.c F) (key.r F))
    (lookup : RankRow2039 → Option T) (check : T → Bool)
    (check_sound : ∀F,check F=true→valid F) : GridPaidSoundChecker2039 B :=
  ⟨gridProducerLookupCheck2039 key lookup check,
   gridProducerLookup_sound2039 (B:=B) key valid produce lookup check check_sound⟩

def gridProducerRosterPaidRecord2039 {T : Type u} {B : Scope} {n : Nat}
    (key : GridProducerKey2039 T) (valid : T → Prop)
    (produce : ∀F,valid F→GridSpan (key.a F) (key.b F) (key.c F) (key.r F))
    (rows : Fin n → T) (lookup : RankRow2039 → Option (Fin n))
    (all_valid : ∀i,valid (rows i)) : GridPaidSoundChecker2039 B :=
  ⟨gridProducerRosterCheck2039 key rows lookup,
   gridProducerRoster_sound2039 (B:=B) key valid produce rows lookup all_valid⟩

#print axioms gridProducerRow_exactGrid2039
#print axioms gridProducerLookup_sound2039
#print axioms gridProducerRoster_sound2039
#print axioms gridProducerLookupPaidRecord2039
#print axioms gridProducerRosterPaidRecord2039
end RectangularH3.DotFiniteNarrow2039
