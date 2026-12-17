import ShortKernelBases131
import FourierOwnership130

/-! The exact placement of the three disjoint owner lists in physical
columns, and the identification with the column-kernel owner families. -/
namespace RectangularH3.FortyEight.FourierShort
open RectangularH3.Fourier130
noncomputable section
variable {p q s n : ℕ}

def shortCol131 (hpq : p ≤ q) (hroom : p+n*p≤q) : ShortOwner p s n → Fin q
  | .inl i => Fin.castLE hpq i
  | .inr (.inl i) => Fin.castLE hpq i.val
  | .inr (.inr g) => (Fin.castLE hroom) (Fin.natAdd p (finProdFinEquiv g))

theorem shortOrd_ge (hpq : p ≤ q) (hroom : p+n*p≤q) (g : Fin n × Fin p) :
    p ≤ (shortCol131 (s := s) hpq hroom (.inr (.inr g))).val := by
  change p ≤ p + _
  omega

theorem shortOrd_inj (hpq : p ≤ q) (hroom : p+n*p≤q) :
    Function.Injective (fun g => shortCol131 (s := s) hpq hroom (.inr (.inr g))) :=
  (short_per_list (s := 0) hpq (Nat.zero_le p) hroom).2.2

def shortOwn131 (hpq : p ≤ q) (hroom : p+n*p≤q) (j : Fin q) : Option (Fin n × Fin p) := by
  classical
  exact if h : ∃ g, shortCol131 (s := s) hpq hroom (.inr (.inr g)) = j then
    some (Classical.choose h) else none

theorem shortOwn_some (hpq : p ≤ q) (hroom : p+n*p≤q) (j : Fin q) (g : Fin n × Fin p) :
    shortOwn131 (s := s) hpq hroom j = some g ↔ shortCol131 (s := s) hpq hroom (.inr (.inr g)) = j := by
  classical
  unfold shortOwn131
  split
  · rename_i he
    constructor
    · intro hh
      have hh' : Classical.choose he = g := Option.some.inj hh
      rw [← hh']
      exact Classical.choose_spec he
    · intro hh
      exact congrArg some ((shortOrd_inj (s := s) hpq hroom)
        ((Classical.choose_spec he).trans hh.symm))
  · rename_i hn
    constructor
    · intro h; cases h
    · intro h; exact (hn ⟨g,h⟩).elim

theorem shortOwn_none (hpq : p ≤ q) (hroom : p+n*p≤q) (j : Fin q) :
    shortOwn131 (s := s) hpq hroom j = none →
      ∀ g, shortCol131 (s := s) hpq hroom (.inr (.inr g)) ≠ j := by
  intro hn g h
  have he := (shortOwn_some (s := s) hpq hroom j g).2 h
  rw [hn] at he
  cases he

def shortLam131 (xi dummy : ℂ) (j : Fin q) : ℂ :=
  if j.val < p then xi ^ j.val else dummy

def shortWts131 (xi zeta u dummy : ℂ) (hpq : p ≤ q) (i : Fin p) : ℂ :=
  let j := Fin.castLE hpq i
  u*zeta^j.val/(u*zeta^j.val-shortLam131 (p := p) xi dummy j)

theorem short_dummies131 (xi dummy : ℂ) (hpq : p ≤ q) (hroom : p+n*p≤q)
    (j : Fin q) (g : Fin n × Fin p)
    (h : shortOwn131 (s := s) hpq hroom j = some g) :
    shortLam131 (p := p) xi dummy j = dummy := by
  rw [←(shortOwn_some (s := s) hpq hroom j g).1 h]
  exact if_neg (not_lt.mpr (shortOrd_ge hpq hroom g))

theorem short_base_mask131 (xi dummy : ℂ) (hpq : p ≤ q) (hroom : p+n*p≤q)
    (hξ : Function.Injective (fun i : Fin p => xi^i.val))
    (hdummy : ∀ i : Fin p, xi^i.val ≠ dummy)
    (j : Fin q) (i : Fin p) (h : xi^i.val = shortLam131 (p := p) xi dummy j) :
    shortCol131 (s := s) hpq hroom (.inl i) = j := by
  by_cases hj : j.val < p
  · have he : xi^i.val = xi^(⟨j.val,hj⟩ : Fin p).val := by simpa [shortLam131,hj] using h
    exact Fin.ext (congrArg (fun x : Fin p => x.val) (hξ he))
  · exact (hdummy i (by simpa [shortLam131,hj] using h)).elim

theorem short_extra_mask131 (xi zeta u dummy : ℂ) (hpq : p ≤ q) (hroom : p+n*p≤q)
    (hinj : Function.Injective (fun j : Fin q =>
      u*zeta^j.val/(u*zeta^j.val-shortLam131 (p := p) xi dummy j)))
    (j : Fin q) (i : Freq p s)
    (h : shortWts131 xi zeta u dummy hpq i.val =
       u*zeta^j.val/(u*zeta^j.val-shortLam131 (p := p) xi dummy j)) :
    shortCol131 hpq hroom (.inr (.inl i)) = j :=
  hinj h

variable {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]

set_option maxHeartbeats 250000 in
omit [Module ℂ Tail] in
theorem attach_short_sites131 (xi zeta u dummy : ℂ) (hpq : p ≤ q) (hroom : p+n*p≤q)
    (alpha : Fin n → Fin p → ℂ) (j : Fin q) :
    ∃ loc : {o : ShortOwner p s n // shortCol131 hpq hroom o = j} ↪
        SiteOwnerIndex (shortOwn131 (s := s) hpq hroom j),
      ∀ o, paddedSiteOwners (Tail := Tail) (u*zeta^j.val) (shortLam131 (p := p) xi dummy j)
        alpha (shortOwn131 (s := s) hpq hroom j) (loc o) =
        shortOwnerX xi dummy alpha (shortWts131 xi zeta u dummy hpq) o.val := by
  classical
  let C := shortCol131 (s := s) hpq hroom
  let own := shortOwn131 (s := s) hpq hroom
  let good (v : Option (Fin n × Fin p)) : Prop :=
    ∃ loc : {o : ShortOwner p s n // C o = j} ↪ SiteOwnerIndex v,
      ∀ o, paddedSiteOwners (Tail := Tail) (u*zeta^j.val) (shortLam131 (p := p) xi dummy j)
        alpha v (loc o) = shortOwnerX xi dummy alpha (shortWts131 xi zeta u dummy hpq) o.val
  change good (own j)
  cases h : own j with
  | none =>
    have hno (g : Fin n × Fin p) : C (.inr (.inr g)) ≠ j :=
      shortOwn_none hpq hroom j h g
    have hii {i l : Fin p} (hi : C (.inl i) = j) (hl : C (.inl l) = j) : i=l :=
      Fin.ext (congrArg (fun x : Fin q => x.val) (hi.trans hl.symm))
    have hEE {i l : Freq p s} (hi : C (.inr (.inl i)) = j) (hl : C (.inr (.inl l)) = j) : i=l :=
      Subtype.ext (Fin.ext (congrArg (fun x : Fin q => x.val) (hi.trans hl.symm)))
    let f : {o : ShortOwner p s n // C o = j} → Fin 2
      | ⟨.inl _,_⟩ => 0
      | ⟨.inr (.inl _),_⟩ => 1
      | ⟨.inr (.inr g),hg⟩ => (hno g hg).elim
    let g : {o : ShortOwner p s n // C o = j} ↪ Fin 2 := ⟨f, by
      rintro ⟨i,hi⟩ ⟨l,hl⟩ he
      apply Subtype.ext
      rcases i with i|i
      · rcases l with l|l
        · exact congrArg Sum.inl (hii hi hl)
        · rcases l with l|l
          · change (0 : Fin 2) = 1 at he
            exact ((by decide : (0 : Fin 2) ≠ 1) he).elim
          · exact (hno l hl).elim
      · rcases i with i|i
        · rcases l with l|l
          · change (1 : Fin 2) = 0 at he
            exact ((by decide : (1 : Fin 2) ≠ 0) he).elim
          · rcases l with l|l
            · exact congrArg (Sum.inr ∘ Sum.inl) (hEE hi hl)
            · exact (hno l hl).elim
        · exact (hno i hi).elim⟩
    dsimp only [good]
    refine ⟨g,?_⟩
    rintro ⟨o,ho⟩
    rcases o with i|⟨i|oi⟩
    · have he : j.val = i.val := (congrArg (fun x : Fin q => x.val) ho).symm
      have hl : shortLam131 (p := p) xi dummy j = xi^i.val := by simp [shortLam131,he]
      change (mainSiteOwners (H := Fin n) (u*zeta^j.val) (shortLam131 (p := p) xi dummy j) 0,
        (0 : Tail)) = lift4 (b (xi^i.val))
      rw [hl]
      rfl
    · have he : Fin.castLE hpq i.val = j := ho
      change (mainSiteOwners (H := Fin n) (u*zeta^j.val) (shortLam131 (p := p) xi dummy j) 1,
        (0 : Tail)) = lift4 (a (shortWts131 xi zeta u dummy hpq i.val))
      simp [mainSiteOwners,lift4,shortWts131,he]
    · exact (hno oi ho).elim
  | some g =>
    have hg : C (.inr (.inr g)) = j := (shortOwn_some hpq hroom j g).1 h
    have hge : p ≤ j.val := hg ▸ shortOrd_ge (s := s) hpq hroom g
    have ho (o : {o : ShortOwner p s n // C o = j}) : o.val = .inr (.inr g) := by
      obtain ⟨x,hx⟩ := o
      rcases x with i|⟨i|oi⟩
      · have hi : j.val < p := hx ▸ i.isLt
        omega
      · have hi : j.val < p := hx ▸ i.val.isLt
        omega
      · exact congrArg (Sum.inr ∘ Sum.inr) (shortOrd_inj hpq hroom (hx.trans hg.symm))
    let f : {o : ShortOwner p s n // C o = j} ↪ Fin 1 :=
      ⟨fun _ => 0,fun o i _ => Subtype.ext ((ho o).trans (ho i).symm)⟩
    dsimp only [good]
    refine ⟨f,?_⟩
    intro o
    rw [ho o]
    obtain ⟨h₀,i₀⟩ := g
    have hl : shortLam131 (p := p) xi dummy j = dummy := if_neg (not_lt.mpr hge)
    simp [paddedSiteOwners,solitaryOrdinaryOwner,shortOwnerX,liftOrd,hl]

#print axioms shortOwn_some
#print axioms short_base_mask131
#print axioms short_extra_mask131
#print axioms attach_short_sites131
end
end RectangularH3.FortyEight.FourierShort
