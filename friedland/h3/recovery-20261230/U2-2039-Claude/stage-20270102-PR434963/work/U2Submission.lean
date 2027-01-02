import U2CoreBand

namespace RectangularH3.U2Jan.Submission
open Boundary
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
variable {a b c t : ℕ}

def ShortLeft (a b c : ℕ) :=
  let t := c-(a+b-2)
  Narrow.ShortRest a b c ∧
    (b≤2000 ∨ t*t<14*b ∨ (b<5*t+140 ∧ b≤3184 ∧
        (b<3*t+150 ∨ ¬(a ∣ expected a b c ∨ Compact.Ample a b c))))

theorem reduce_short (h : Narrow.ShortRest a b c)
    (f : ShortLeft a b c → GridSpan a b c (expected a b c)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨lo,up,_,_,ht,_,small,_⟩ := h.1
  let t := c-(a+b-2)
  change 5≤t at ht
  have eq : c=a+b-2+t := by unfold t at *;omega
  by_cases sm : b≤2000
  · exact f ⟨h,.inl sm⟩
  have hb : 2001≤b := by omega
  have ht' : t<610 := (small.resolve_left sm).1
  by_cases e : t*t<14*b
  · exact f ⟨h,.inr (.inl e)⟩
  by_cases w : 5*t+140≤b
  · exact (congrArg (fun x => GridSpan a b x (expected a b x)) eq).mpr
      (Room.root_band lo up hb (by omega) w)
  by_cases v : b<3*t+150
  · exact f ⟨h,.inr (.inr ⟨by omega,by omega,.inl v⟩)⟩
  by_cases j : a ∣ expected a b c ∨ Compact.Ample a b c
  · exact Compact.wideStrip lo up hb (by omega) (by omega) eq j
  exact f ⟨h,.inr (.inr ⟨by omega,by omega,.inr j⟩)⟩

theorem short_iff :
    (∀ a b c, CertificateScope.short a b c → GridSpan a b c (expected a b c)) ↔
    (∀ a b c, ShortLeft a b c → Endpoint.Radial a b c (expected a b c)) := by
  rw [Narrow.short]
  exact ⟨fun h a b c e => Endpoint.equivalence.mpr (h a b c e.1),
    fun h a b c e => reduce_short e (fun j => Endpoint.equivalence.mp (h a b c j))⟩

def Middle (a b t : ℕ) :=
  BlockRange a b t ∧ ¬Edge a b t ∧ Narrow.Left a b (a+b-2+t) ∧
    ¬(a ∣ expected a b (a+b-2+t) ∨ Compact.Ample a b (a+b-2+t)) ∧ Low a b t

def Outer (a b t : ℕ) :=
  Core a b t ∧ ¬Edge a b t ∧ Narrow.Left a b (a+b-2+t) ∧ b<3*t+150

theorem central_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Middle a b t → Goal a b t) ∧
    (∀ a b t, P a b t → Outer a b t → Low a b t → Goal a b t) ∧
    (∀ a b t, P a b t → Outer a b t → High a b t → Goal a b t) := by
  constructor
  · intro f
    exact ⟨fun a b t p h => f a b t p h.1.1 h.2.1,
      fun a b t p h _ => f a b t p h.1 h.2.1,fun a b t p h _ => f a b t p h.1 h.2.1⟩
  rintro ⟨m,l,r⟩ a b t p h ne
  apply Narrow.reduce
  intro left
  by_cases w : b<3*t+150
  · have o : Outer a b t := ⟨h,ne,left,w⟩
    exact (cases_of_left h ne).elim (l _ _ _ p o) (r _ _ _ p o)
  by_cases easy : 5*t+140≤b
  · exact core_grid h easy
  have hb := h.2.2.1
  have low : Low a b t := (cases_of_left h ne).resolve_right (fun u => by have := u.1;omega)
  by_cases ok : a ∣ expected a b (a+b-2+t) ∨ Compact.Ample a b (a+b-2+t)
  · exact Compact.wideStrip h.1 h.2.1 hb (by omega) (by omega) rfl ok
  exact m _ _ _ p ⟨⟨h,by omega,by omega⟩,ne,left,ok,low⟩

theorem middle_of_arrays (h : Middle a b t)
    (f : ∀ i, (layout h.1).Raw i b (a+b-2+t)) : Goal a b t := assemble h.1 f

theorem examples :
    ShortLeft 8 41 78 ∧
    (Outer 7 20000 6668 ∧ Low 7 20000 6668) ∧
    (Outer 8 20000 13337 ∧ High 8 20000 13337) := by
  obtain ⟨l1,l2,l3,l4⟩ := low_nonempty
  obtain ⟨h1,h2,h3,h4⟩ := high_nonempty
  exact ⟨⟨short_nonempty,.inl (by decide)⟩,⟨⟨l1,l2,l3,by decide⟩,l4⟩,⟨⟨h1,h2,h3,by decide⟩,h4⟩⟩

#print axioms Expanded.all_sixty
#print axioms Expanded.reduction
#print axioms Room.root_band
#print axioms Compact.wideStrip
#print axioms Uniform.all_inputs
#print axioms Repeat.lemma810
#print axioms Repeat.lemma810_exists
#print axioms Interpolate.regularize
#print axioms Compact.Plan.from_raw
#print axioms short_iff
#print axioms central_iff
#print axioms middle_of_arrays
#print axioms examples
end RectangularH3.U2Jan.Submission
