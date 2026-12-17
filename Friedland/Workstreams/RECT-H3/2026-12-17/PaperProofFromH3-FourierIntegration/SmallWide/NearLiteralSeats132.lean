import NearSlots131
import Mathlib.Data.Fintype.Sigma

/-! A NEAR12 zero-tail receiver: each packet seats its evaluation
labels injectively. At a seat the ordinary product and the selected
derivatives all have distinct original middle indices. -/
namespace RectangularH3.SmallWide.Near132

structure Layout (P : Type*) (len : P → ℕ) (r e : ℕ) where
  label : (Σ p, Fin (len p)) ↪ Fin r
  seat : ∀ p, Fin (len p) ↪ Fin e
  middle : ∀ p, Fin (len p) → Finset (Fin (len p))

variable {P : Type*} {len : P → ℕ} {r e : ℕ}

abbrev Layout.Ticket (L : Layout P len r e) :=
  Σ p : P, Σ v : Fin (len p), {j : Fin (len p) // j ∈ L.middle p v}

def Layout.pos (L : Layout P len r e) (t : L.Ticket) : Fin e := L.seat t.1 t.2.1
def Layout.mid (L : Layout P len r e) (t : L.Ticket) : Fin r := L.label ⟨t.1,t.2.2.val⟩
def Layout.ev (L : Layout P len r e) (t : L.Ticket) : Fin r := L.label ⟨t.1,t.2.1⟩

theorem Layout.ev_consistent (L : Layout P len r e) (t u : L.Ticket)
    (h : L.ev t = L.ev u) : L.pos t = L.pos u := by
  have hh : (⟨t.1,t.2.1⟩ : Σ p, Fin (len p)) = ⟨u.1,u.2.1⟩ :=
    L.label.injective h
  exact congrArg (fun a : Σ p, Fin (len p) => L.seat a.1 a.2) hh

theorem Layout.mid_inj_on_slot (L : Layout P len r e) (t u : L.Ticket)
    (hp : L.pos t = L.pos u) (hm : L.mid t = L.mid u) : t = u := by
  rcases t with ⟨p,v,j⟩
  rcases u with ⟨q,w,i⟩
  have he : (⟨p,j.val⟩ : Σ p, Fin (len p)) = ⟨q,i.val⟩ := L.label.injective hm
  have pq : p=q := congrArg Sigma.fst he
  subst q
  have vw : v=w := (L.seat p).injective hp
  subst w
  have ji : j=i := Subtype.ext (eq_of_heq ((Sigma.mk.inj_iff.mp he).2))
  rw [ji]

abbrev Layout.At (L : Layout P len r e) (h : Fin e) := {t : L.Ticket // L.pos t = h}
noncomputable def Layout.middleEmbedding (L : Layout P len r e) (h : Fin e) : L.At h ↪ Fin r :=
  ⟨fun t => L.mid t.val, fun t u he =>
    Subtype.ext (L.mid_inj_on_slot t.val u.val (t.property.trans u.property.symm) he)⟩

/-- The input slot theorem gives capacity to the actual packet labels.
Pad the true evaluation weights, then use the same inverse permutation
to recover an injection on those evaluation labels. -/
theorem real_seats_of_padded_assignment {m e : ℕ} (h : m ≤ e)
    (load : Fin e → ℕ) (w : Fin m → ℕ) :
    ∃ f : Fin m ↪ Fin e, ∀ i,
      RectangularH3.SmallWide.Near131.addPacket load
        (RectangularH3.SmallWide.Near131.padPacket (Fin.castLEEmb h) w) (f i) =
          load (f i) + w i := by
  exact ⟨RectangularH3.SmallWide.Near131.assignPacket (Fin.castLEEmb h) load w,
    RectangularH3.SmallWide.Near131.addPacket_actual (Fin.castLEEmb h) load w⟩

#print axioms Layout.mid_inj_on_slot
#print axioms Layout.ev_consistent
#print axioms real_seats_of_padded_assignment
end RectangularH3.SmallWide.Near132
