import CenteredTally137
import CenteredExterior110

/-! Reusable vacancy allocation for the paper's unguarded slot test.
This only allocates truly free original exterior labels. It does not
fill a vacancy by reusing a reserved label, or ask for an arbitrary
new row of full rank. -/
namespace RectangularH3.Centered.Bank.SlotMap
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

abbrev Label (B : Bank C g c) :=
  Σ j : Fin B.depth, Fin (C.roster.n (B.idx j.succ))

variable (V : SlotMap B)

def load (k : Fin B.e) := ∑ j, (V.instructions j k).length

abbrev Free := {p : Label B // V.active p.1 = false}

abbrev Vacancy := Σ k : Fin B.e, Fin (B.k-V.load k)

structure Allocation where
  draw : V.Vacancy ↪ Label B
  free : ∀ q, V.active (draw q).1 = false

/-- The only global condition in the vacancy step is a scalar cardinal
budget; all consistency between physical labels is built by injection. -/
theorem allocation (cap : ∀ k, V.load k ≤ B.k)
    (budget : B.e*B.k ≤ (∑ k, V.load k) + Fintype.card V.Free) :
    Nonempty V.Allocation := by
  classical
  have hn : Fintype.card V.Vacancy ≤ Fintype.card V.Free := by
    change Fintype.card (Σ k : Fin B.e, Fin (B.k - V.load k)) ≤ _
    rw [missing_slots_card110 (V.load) cap]
    omega
  let inj : V.Vacancy ↪ V.Free :=
    (Fintype.equivFin V.Vacancy).toEmbedding.trans
    ((Fin.castLEEmb hn).trans (Fintype.equivFin V.Free).symm.toEmbedding)
  exact ⟨⟨inj.trans (Function.Embedding.subtype _),fun q => (inj q).property⟩⟩

namespace Allocation
variable {V : SlotMap B} (F : V.Allocation)

def seat (p : Label B) : Option (Fin B.e) := by
  classical
  exact if h : ∃ q, F.draw q = p then some h.choose.1 else none

theorem seat_iff (p : Label B) (k : Fin B.e) :
    F.seat p = some k ↔ ∃ q, q.1 = k ∧ F.draw q = p := by
  classical
  unfold seat
  split
  · rename_i h
    simp only [Option.some.injEq]
    refine ⟨fun e => ⟨h.choose,e,h.choose_spec⟩,?_⟩
    rintro ⟨q,hq,e⟩
    rw [F.draw.injective (h.choose_spec.trans e.symm)]
    exact hq
  rename_i hn
  refine ⟨fun h => ?_,?_⟩
  · contradiction
  rintro ⟨q,_,hq⟩
  exact (hn ⟨q,hq⟩).elim

theorem no_seat (p : Label B) (h : V.active p.1 = true) :
    F.seat p = none := by
  classical
  unfold seat
  split
  · rename_i he
    have hh := F.free he.choose
    rw [he.choose_spec,h] at hh
    contradiction
  rfl

theorem seats_exact (k : Fin B.e) :
    (∑ p : Label B, if F.seat p = some k then (1 : ℕ) else 0) = B.k - V.load k := by
  classical
  let sub : Fin (B.k-V.load k) ↪ Label B :=
    ⟨fun j => F.draw ⟨k,j⟩,fun i j e => by
      have h : (⟨k,i⟩ : V.Vacancy) = ⟨k,j⟩ := F.draw.injective e
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have he : (Finset.univ.filter fun p : Label B => F.seat p = some k) =
    Finset.univ.map sub := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,seat_iff]
    constructor
    · rintro ⟨⟨j,q⟩,hj,he⟩
      change j = k at hj
      subst j
      exact ⟨q,he⟩
    · rintro ⟨j,h⟩
      exact ⟨⟨k,j⟩,rfl,h⟩
  rw [← Finset.sum_filter,he]
  simp

/-- The completed slot function preserves every old tag. Only the
inactive donor's labels can be taken from the vacancy allocation. -/
def completed : SlotMap B :=
  ⟨(fun j p => if V.active j then V.slot j p else F.seat ⟨j,p⟩),
    V.active,
    fun j h p q k hp hq => V.only j h p q k
      (by simpa only [h,if_true] using hp) (by simpa only [h,if_true] using hq)⟩

end Allocation

#print axioms allocation
#print axioms Allocation.seats_exact
end
end RectangularH3.Centered.Bank.SlotMap
