import ArcRow27
import FanGrid26
import OneTailPlan

/-! Shared colour plus two old cross receivers per new pair. -/
namespace RectangularH3.OneSided.Many.Fan.Coupled
noncomputable section
open TailPlus (Wide Tail)
open _root_.RectangularH3.OneSided.Many.Fan.Uniform (Plan)
open Fin.NatCast
open Uniform.Arc (row anchor paint row_color row_safe paint_inj)
set_option linter.unusedSectionVars false
variable {t n : ℕ}

abbrev X (t : ℕ) := Option (Fin t)
abbrev S (t : ℕ) := X t × Fin 2
abbrev T (t : ℕ) := S t ⊕ Fin t
abbrev Q (t : ℕ) := Tail (T t)
abbrev M (t : ℕ) := 3*t+5
abbrev P (t n : ℕ) := Wide (M t) n (T t)
abbrev K (t : ℕ) := Bucket (M t)
abbrev Col (t : ℕ) := Fin (M t)
abbrev Ch (t : ℕ) := Option (Q t) ≃ Col t
abbrev W (t n : ℕ) := M t ≤ 2*n
abbrev Rcv (n : ℕ) := Fin 2 × Fin n

theorem ctl (t : ℕ) : Plan (M t) 2 (t+2) (t+1) := by
  constructor <;> (try unfold M) <;> omega

def ownCode : Option (X t) → Option (Q t)
  | none => none
  | some none => some (.inl 1)
  | some (some i) => some (.inr (.inr i))

theorem ownCode_inj : Function.Injective (ownCode (t:=t)) := by
  rintro (_|_|i) (_|_|j) e <;> simp_all [ownCode]

def colNo (t : ℕ) : Option (X t) ≃ Fin (t+2) :=
  Fintype.equivFinOfCardEq (by simp [X])

theorem pick_chart (t n : ℕ) :
    ∃ f : Ch t, ∀ x, f (ownCode x) = paint (ctl t) n 0 (colNo t x) := by
  let e : Ch t := Fintype.equivFinOfCardEq (by
    simp only [Q,T,S,Tail,X,M,Fintype.card_option,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin];omega)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _
    (fun x => paint (ctl t) n 0 (colNo t x)) (e.injective.comp ownCode_inj)
    (by
      intro i j h
      have he : ((0:Fin 2),colNo t i)=(0,colNo t j) := paint_inj (ctl t) n h
      exact (colNo t).injective (Prod.mk.inj he).2)
  exact ⟨e.trans σ, hσ⟩

def head (h : W t n) : X t ↪ Fin n :=
  let e : X t ≃ Fin (t+1) := Fintype.equivFinOfCardEq (by simp [X])
  ⟨fun x => ⟨(e x).val,by have := (e x).isLt; unfold W M at h; omega⟩,
   fun _ _ eq => e.injective (Fin.ext (congrArg (fun z : Fin n => z.val) eq))⟩

def sendQ (z : S t) : Q t := .inr (.inl z)
def live (f : Ch t) (z : S t) : Col t := f (some (sendQ z))
def zed (f : Ch t) : Col t := f (some (.inl 0))

theorem live_inj (f : Ch t) : Function.Injective (live f) :=
  fun _ _ e => Sum.inl.inj (Sum.inr.inj (Option.some.inj (f.injective e)))

theorem live_ne (f : Ch t) (z : S t) : live f z ≠ zed f :=
  fun e => by cases Option.some.inj (f.injective e)

def opposite : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

def paired (h : W t n) (z : S t) : Rcv n := (opposite z.2,head h z.1)

def claimed (h : W t n) (f : Ch t) (z : S t) : Rcv n :=
  (Offset.pairPack n).symm ⟨(live f z).val,lt_of_lt_of_le (live f z).isLt h⟩

theorem pick_swap (h : W t n) (f : Ch t) :
    ∃ σ : Equiv.Perm (Rcv n), ∀ z, σ (paired h z)=claimed h f z := by
  refine Equiv.Perm.exists_extending_pair _ _ ?_ ?_
  · intro i j he
    exact Prod.ext ((head h).injective (congrArg Prod.snd he)) (opposite.injective (congrArg Prod.fst he))
  · intro i j he
    exact live_inj f (Fin.ext (congrArg (fun z : Fin (2*n) => z.val) ((Offset.pairPack n).symm.injective he)))

structure Chart (t n : ℕ) where
  h : W t n
  f : Ch t
  σ : Equiv.Perm (Rcv n)
  fixed : ∀ x, f (ownCode x)=paint (ctl t) n 0 (colNo t x)
  agreement : ∀ z, σ (paired h z)=claimed h f z

def chart (h : W t n) : Chart t n :=
  ⟨h,(pick_chart t n).choose,(pick_swap h (pick_chart t n).choose).choose,
    (pick_chart t n).choose_spec,(pick_swap h (pick_chart t n).choose).choose_spec⟩

def slide (σ : Equiv.Perm (Rcv n)) : Lot (M t) n → Lot (M t) n
  | (.inl u,i) => (.inl (σ (u,i)).1,(σ (u,i)).2)
  | (.inr j,i) => (.inr j,i)

def move (C : Chart t n) : Equiv.Perm (Lot (M t) n) where
  toFun := slide C.σ
  invFun := slide C.σ.symm
  left_inv := by rintro ⟨i|j,r⟩ <;> simp [slide]
  right_inv := by rintro ⟨i|j,r⟩ <;> simp [slide]

def g (C : Chart t n) : P t n → Col t := Sum.elim (group ∘ move C) (C.f ∘ some)
abbrev recv (u : Fin 2) (i : Fin n) : P t n := .inl (.inl u,i)
abbrev old (d : Col t) (i : Fin n) : P t n := .inl (.inr d,i)

theorem marked (C : Chart t n) (x : X t) (u : Fin 2) :
    g C (recv (opposite u) (head C.h x))=live C.f (x,u) := by
  change (((Offset.pairPack n (C.σ (paired C.h (x,u)))).val) : Fin (M t))=_
  rw [C.agreement,claimed,Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (live C.f (x,u)).isLt)

#print axioms pick_chart
#print axioms pick_swap
#print axioms marked
end
end RectangularH3.OneSided.Many.Fan.Coupled


namespace RectangularH3.OneSided.Many.Fan.Coupled
noncomputable section
open Uniform.Arc (row anchor paint row_color row_safe)
variable {t n : ℕ}

def sole (t n : ℕ) : Col t := anchor (ctl t) n 0

def order (C : Chart t n) : Ch t :=
  C.f.trans (Equiv.swap (C.f none) (sole t n))

theorem order_none (C : Chart t n) : order C none=sole t n :=
  Equiv.swap_apply_left _ _

def classOf (t n : ℕ) : Option (Q t) → K t
  | none => .inr (sole t n)
  | some (.inl u) => if u=0 then .inl 0 else .inr (sole t n)
  | some (.inr (.inl z)) => .inl z.2
  | some (.inr (.inr _)) => .inr (sole t n)

def tag (C : Chart t n) : Labels (P t n) (M t) → K t :=
  Sum.elim (Sum.elim Prod.fst (fun q => .inr (order C (some q)))) (classOf t n ∘ C.f.symm)

theorem tag_owner (C : Chart t n) (x : Option (X t)) :
    tag C (.inr (C.f (ownCode x)))=.inr (sole t n) := by
  change classOf t n (C.f.symm (C.f (ownCode x)))=_
  rw [Equiv.symm_apply_apply]
  rcases x with _|_|i <;> rfl

theorem tag_z (C : Chart t n) : tag C (.inr (zed C.f))=.inl 0 := by
  change classOf t n (C.f.symm (C.f (some (.inl 0))))=_
  rw [Equiv.symm_apply_apply];rfl

theorem tag_live (C : Chart t n) (z : S t) : tag C (.inr (live C.f z))=.inl z.2 := by
  change classOf t n (C.f.symm (C.f (some (sendQ z))))=_
  rw [Equiv.symm_apply_apply];rfl

def carryMap (C : Chart t n) (j : Col t) : (Col t × Fin n) ↪ P t n :=
  ⟨fun r => .inl ((move C).symm (donor C.h (.inr j) r)),
    fun _ _ e => donor_injective C.h _ ((move C).symm.injective (Sum.inl.inj e))⟩

theorem carry_color (C : Chart t n) (j : Col t) (r : Col t × Fin n) :
    g C (carryMap C j r)=r.1 := by
  change group (move C ((move C).symm (donor C.h (.inr j) r)))=r.1
  rw [Equiv.apply_symm_apply,donor_group]

theorem carry_recv (C : Chart t n) (j : Col t) (r : Col t × Fin n) (i : Fin n) :
    carryMap C j r ≠ old j i := by
  intro e
  have he := (move C).symm_apply_eq.mp (Sum.inl.inj e)
  exact donor_ne C.h (.inr j) r i he

def own (C : Chart t n) (x : Option (X t)) : P t n :=
  .inl ((move C).symm (row (ctl t) C.h 0 (colNo t x)))

theorem own_eq (C : Chart t n) (x : Option (X t)) : g C (own C x) = C.f (ownCode x) := by
  change group (move C ((move C).symm (row (ctl t) C.h 0 (colNo t x))))=_
  rw [Equiv.apply_symm_apply,row_color,C.fixed]

def fan (C : Chart t n) : Route (.inr (sole t n)) (g C) (tag C) where
  owner := own C
  diff := by
    intro x y e
    change g C (own C x)=g C (own C y) at e
    rw [own_eq,own_eq] at e
    exact ownCode_inj (C.f.injective e)
  extraPair := by
    intro x
    change tag C (.inr (g C (own C x)))=_
    rw [own_eq,tag_owner]
  recvSafe := by
    intro i x e
    have he := (move C).symm_apply_eq.mp (Sum.inl.inj e.symm)
    have he' := congrArg Prod.fst he
    change Sum.inl _=Sum.inr _ at he'
    cases he'
  core := carryMap C _
  coreColors := carry_color C _
  coreReceivers := carry_recv C _
  donorSafe := fun r x e => row_safe (ctl t) C.h 0 (colNo t x) r
    ((move C).symm.injective (Sum.inl.inj e.symm))
  send := ⟨fun i => .inr (.inr (.inr i)),fun _ _ e => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e))⟩
  color := ⟨fun i => C.f (ownCode (some (some i))),fun _ _ e =>
    Option.some.inj (Option.some.inj (ownCode_inj (C.f.injective e)))⟩
  colors := fun _ => rfl
  extraMarked := fun i => tag_owner C (some (some i))
  ownerSafe := fun _ _ => by simp [own]
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [carryMap]

def avoid (q : Q t) : T t ↪ Q t :=
  ⟨fun y => Equiv.swap q (.inl 0) (.inr y),
    fun _ _ e => Sum.inr.inj ((Equiv.swap _ _).injective e)⟩

theorem avoid_ne (q : Q t) (y : T t) : avoid q y ≠ q := by
  intro h
  have he : Equiv.swap q (.inl 0) (.inl 0)=q := Equiv.swap_apply_right _ _
  have := (Equiv.swap q (.inl 0)).injective (show Equiv.swap q (.inl 0) (.inr y)=_
    from h.trans he.symm)
  cases this

def normal (C : Chart t n) (q : Q t) :
    TailActual.Route (.inr (order C (some q))) (g C) (tag C) where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  core := carryMap C _
  coreColors := carry_color C _
  coreReceivers := carry_recv C _
  donorSafe := fun _ => by simp [carryMap]
  send := ⟨fun y => .inr (avoid q y),fun _ _ e => (avoid q).injective (Sum.inr.inj e)⟩
  color := ⟨C.f ∘ some ∘ avoid q,C.f.injective.comp ((Option.some_injective _).comp (avoid q).injective)⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun y e => avoid_ne q y (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [carryMap]

theorem pure (C : Chart t n) (j : Col t) (s : Option (P t n) → ℂ) (hs : Function.Injective s)
    (lam : P t n → ℂ) (hl : Function.Injective lam) :
    ∃ v, SlotClears (g C) (tag C) (.inr j) s lam v := by
  obtain ⟨_|q, rfl⟩ := (order C).surjective j
  · rw [order_none]
    exact ⟨_,slot_clear (fan C) (fun _ => rfl) s hs lam hl⟩
  · exact ⟨_,TailActual.slot_clear (normal C q) (fun _ => rfl) s hs lam hl⟩

#print axioms fan
#print axioms normal
#print axioms pure
end
end RectangularH3.OneSided.Many.Fan.Coupled
