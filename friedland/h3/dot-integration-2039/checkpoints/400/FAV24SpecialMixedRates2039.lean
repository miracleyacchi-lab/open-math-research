import FAV24RestrictShiftNormalChartV22039
import FAV24SymbolicTransferV32039

namespace RectangularH3.FA2039S
noncomputable section
variable {a b r c : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

/-- A finite refinement of dummy initial groups. Ordinary groups are
untouched. A dummy special group can be split into true special/unused
classes of marks, with new scalar rates supplied only on NON-normal
marks. No cofactor, rank or actual Y/Z specialization is a field. -/
structure SpecialMixedRates2039 (D : OwnerSystem2039 a b r) (H : Type*) where
  normal : Fin r→Bool
  group : Fin r→H
  refines : ∀u v,group u=group v→D.group u=D.group v
  normalGroup : ∀u v,normal v=true→D.group u=D.group v→normal u=true ∧ group u=group v
  offAlpha offBeta : Fin r→ℕ
  offVel : Fin r→Fin a→ℂ
  offDistinct : ∀u v,normal u=false→normal v=false→u≠v→group u=group v→offBeta u≠offBeta v

namespace SpecialMixedRates2039
variable {D : OwnerSystem2039 a b r} (R : SpecialMixedRates2039 D H)

abbrev Normal := {p:D.Transfer//R.normal p.1.1=true}
def select : R.Normal↪D.Transfer := ⟨Subtype.val,Subtype.val_injective⟩
def β (c : ℕ) (u : Fin r) : ℕ := if R.normal u then (D.physicalChart c).β u else R.offBeta u
def shift (c : ℕ) : ℕ := Classical.choose (chooseCommonScale2039 (R.β c))
theorem aboveBeta (c : ℕ) (u : Fin r) : R.β c u<R.shift c :=
  (Classical.choose_spec (chooseCommonScale2039 (R.β c))).2 u

def α (c : ℕ) (u : Fin r) : ℕ := if R.normal u then R.shift c+(D.physicalChart c).α u else R.offAlpha u
def vel (c : ℕ) (u : Fin r) : Fin a→ℂ := if R.normal u then (D.physicalChart c).v u else R.offVel u

theorem sameNormal (u v : Fin r) (h:R.group u=R.group v) : R.normal u=R.normal v := by
  cases e:R.normal v
  · cases f:R.normal u
    · rfl
    · exact False.elim (Bool.false_ne_true (e.symm.trans (R.normalGroup v u f (R.refines u v h).symm).1))
  · exact (R.normalGroup u v e (R.refines u v h)).1

theorem slopeDistinct (c : ℕ) (q : D.Pair) (hne:D.l q≠D.u q)
    (hg:R.group (D.l q)=R.group (D.u q)) : R.β c (D.l q)≠R.β c (D.u q) := by
  have eq := R.sameNormal _ _ hg
  cases h:R.normal (D.u q)
  · have h' : R.normal (D.l q)=false := eq.trans h
    simpa [β,h,h'] using R.offDistinct _ _ h' h hne hg
  · have h' : R.normal (D.l q)=true := eq.trans h
    have he := (D.physicalChart c).slopeDistinct q hne (R.refines _ _ hg)
    simpa [β,h,h'] using he

theorem supportRelation (p:R.Normal) (q:D.Pair)
    (h:cofactorIndexSupport2039 D.src D.q0 D.qs q p.val) :
    R.group (D.l q)=R.group (D.u q) ↔ D.group (D.l q)=D.group (D.u q) := by
  constructor
  · exact R.refines _ _
  · intro eq
    have hn : R.normal (D.u q)=true := (congrArg R.normal (D.supportEval p.val q h)).trans p.2
    exact (R.normalGroup _ _ hn eq).2

theorem supportNormal (p:R.Normal) (q:D.Pair)
    (h:cofactorIndexSupport2039 D.src D.q0 D.qs q p.val)
    (eq:D.group (D.l q)=D.group (D.u q)) :
    R.normal (D.l q)=true ∧ R.normal (D.u q)=true := by
  have hn : R.normal (D.u q)=true := (congrArg R.normal (D.supportEval p.val q h)).trans p.2
  exact ⟨(R.normalGroup _ _ hn eq).1,hn⟩

/-- Construct the entire restricted normal chart in one common special
refinement. The shift exceeds *all* actual β values, and the selected
normal correction scale is then dominated by one common G. -/
def restriction (c : ℕ) : NormalChartRestriction2039 (P':=R.Normal) (H':=H) (D.physicalChart c) := by
  classical
  let center := Classical.choose (choosePacketCenters2039 H)
  have centerInj := Classical.choose_spec (choosePacketCenters2039 H)
  let scale := fun p:R.Normal=>R.shift c+(D.physicalChart c).A p.val
  let G := Classical.choose (chooseCommonScale2039 scale)
  have hG := Classical.choose_spec (chooseCommonScale2039 scale)
  refine {
    select := R.select
    group := R.group
    center := center
    centerInj := centerInj
    α := R.α c
    β := R.β c
    v := R.vel c
    shift := R.shift c
    G := G
    hG := hG.1
    crossMargin := hG.2
    slopeDistinct := R.slopeDistinct c
    supportGroup := ?_
    supportAlpha := ?_
    supportBeta := ?_
    supportVelocity := ?_
  }
  · intro q p h
    exact R.supportRelation p q h
  · intro q p h eq
    obtain ⟨hl,hu⟩ := R.supportNormal p q h eq
    simp [α,hl,hu]
  · intro q p h eq
    obtain ⟨hl,hu⟩ := R.supportNormal p q h eq
    simp [β,hl,hu]
  · intro q p h eq
    obtain ⟨hl,hu⟩ := R.supportNormal p q h eq
    simp [vel,hl,hu]

#print axioms aboveBeta
#print axioms supportRelation
#print axioms supportNormal
#print axioms restriction
end SpecialMixedRates2039
end
end RectangularH3.FA2039S
