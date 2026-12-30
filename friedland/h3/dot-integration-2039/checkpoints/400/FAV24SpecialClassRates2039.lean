import FAV24SpecialOrderedChart2039

namespace RectangularH3.FA2039S
open RectangularH3
noncomputable section
variable {a b r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

/-- Fully discrete input for ordered special packets. The old dummy
coordinate groups refine into true physical packets. Every normal
packet retains all its original marks. Special marks are partitioned
by natural-number velocity classes; a class has exactly one exterior
recipient. Unused marks carry zero velocity. -/
structure SpecialClassData2039 (D : OwnerSystem2039 a b r) (H : Type*) where
  normal special : Fin r→Bool
  group : Fin r→H
  refines : ∀u v,group u=group v→D.group u=D.group v
  normalGroup : ∀u v,normal v=true→D.group u=D.group v→normal u=true ∧ group u=group v
  specialGroup : ∀u v,group u=group v→special u=special v
  disjoint : ∀u,special u=true→normal u=false
  cls : Fin r→ℕ
  color : Fin r→Fin a
  colorClass : ∀u v,special u=true→special v=true→group u=group v→cls u=cls v→color u=color v
  colorAway : ∀u,special u=true→color u≠D.owner u ∧ color u≠D.next (D.owner u)

namespace SpecialClassData2039
variable {D : OwnerSystem2039 a b r} (C : SpecialClassData2039 D H)
def scale : ℕ := Classical.choose (chooseCommonScale2039 C.cls)
theorem clsBound (u : Fin r) : C.cls u<C.scale := (Classical.choose_spec (chooseCommonScale2039 C.cls)).2 u

def offAlpha (u:Fin r) := if C.special u then C.cls u else 0
def offBeta (u:Fin r) := C.scale+u.val
def offVel (u:Fin r) (i:Fin a) : ℂ := if C.special u then (if i=C.color u then 1 else 0) else 0

def rates : SpecialMixedRates2039 D H where
  normal := C.normal
  group := C.group
  refines := C.refines
  normalGroup := C.normalGroup
  offAlpha := C.offAlpha
  offBeta := C.offBeta
  offVel := C.offVel
  offDistinct := by
    intro u v _ _ ne _ eq
    unfold offBeta at eq
    exact ne (Fin.ext (Nat.add_left_cancel eq))

def deleted (q:D.Pair) : Bool := decide (C.special (D.l q)=true ∧ C.special (D.u q)=true ∧
    C.group (D.l q)=C.group (D.u q) ∧ C.cls (D.l q)≠C.cls (D.u q))

theorem deletedRead (q:D.Pair) (h:C.deleted q=true) :
    C.special (D.l q)=true ∧ C.special (D.u q)=true ∧ C.group (D.l q)=C.group (D.u q) ∧ C.cls (D.l q)≠C.cls (D.u q) :=
  of_decide_eq_true h

theorem specialRates (c : ℕ) (u:Fin r) (h:C.special u=true) :
    C.rates.α c u=C.cls u ∧ C.rates.β c u=C.scale+u.val ∧
    ∀i,C.rates.vel c u i=if i=C.color u then 1 else 0 := by
  have hn:=C.disjoint u h
  simp [SpecialMixedRates2039.α,SpecialMixedRates2039.β,SpecialMixedRates2039.vel,rates,offAlpha,offBeta,offVel,hn,h]

theorem unusedRates (c : ℕ) (u:Fin r) (h:C.special u=false) (hn:C.normal u=false) :
    C.rates.α c u=0 ∧ C.rates.vel c u=0 := by
  constructor
  · simp [SpecialMixedRates2039.α,rates,offAlpha,hn,h]
  · funext i
    simp [SpecialMixedRates2039.vel,rates,offVel,hn,h]

/-- Pure class/recipient labels give all scalar normalization gates of
the actual special correction chart. No analytic identities remain as
premises of a finite class plan. -/
def ordered (c : ℕ) : OrderedSpecialData2039 (c:=c) C.rates where
  deleted := C.deleted
  color := C.color
  deletedNe := by
    intro q h he
    exact (C.deletedRead q h).2.2.2 (congrArg C.cls he)
  deletedGroup := fun q h=>(C.deletedRead q h).2.2.1
  deletedAlpha := by
    intro q h
    obtain ⟨hl,hu,_,ne⟩ := C.deletedRead q h
    rw [(C.specialRates c _ hl).1,(C.specialRates c _ hu).1]
    exact ne
  deletedRate := by
    intro q h
    obtain ⟨hl,hu,_,_⟩ := C.deletedRead q h
    obtain ⟨al,bl,_⟩ := C.specialRates c _ hl
    obtain ⟨au,bu,_⟩ := C.specialRates c _ hu
    rw [al,bl,au,bu]
    have sl:=C.clsBound (D.l q)
    have su:=C.clsBound (D.u q)
    omega
  deletedAway := by
    intro q h
    obtain ⟨hl,hu,_,_⟩ := C.deletedRead q h
    have hL:=C.colorAway _ hl
    have hU:=C.colorAway _ hu
    have eq : D.owner (D.l q)=D.owner (D.u q) := q.2
    rw [←eq] at hU
    exact ⟨hL,hU⟩
  deletedVel := by
    intro q h
    obtain ⟨hl,hu,_,_⟩ := C.deletedRead q h
    exact ⟨(C.specialRates c _ hl).2.2,(C.specialRates c _ hu).2.2⟩
  keptGroup := by
    intro q h hg
    change C.group (D.l q)=C.group (D.u q) at hg
    have hs := C.specialGroup _ _ hg
    have hn := C.rates.sameNormal _ _ hg
    cases e:C.special (D.u q)
    · have e' : C.special (D.l q)=false := hs.trans e
      cases t:C.normal (D.u q)
      · have t' : C.normal (D.l q)=false := hn.trans t
        obtain ⟨al,vl⟩ := C.unusedRates c _ e' t'
        obtain ⟨au,vu⟩ := C.unusedRates c _ e t
        exact Or.inl ⟨al.trans au.symm,vl.trans vu.symm⟩
      · exact Or.inr ⟨hn.trans t,t⟩
    · have e' : C.special (D.l q)=true := hs.trans e
      have eq : C.cls (D.l q)=C.cls (D.u q) := by
        by_contra ne
        have ht : C.deleted q=true := decide_eq_true ⟨e',e,hg,ne⟩
        exact Bool.false_ne_true (h.symm.trans ht)
      have hc := C.colorClass _ _ e' e hg eq
      obtain ⟨al,_,vl⟩ := C.specialRates c _ e'
      obtain ⟨au,_,vu⟩ := C.specialRates c _ e
      left
      refine ⟨al.trans (eq.trans au.symm),?_⟩
      funext i
      rw [vl,vu,hc]

#print axioms specialRates
#print axioms ordered
end SpecialClassData2039
end
end RectangularH3.FA2039S
