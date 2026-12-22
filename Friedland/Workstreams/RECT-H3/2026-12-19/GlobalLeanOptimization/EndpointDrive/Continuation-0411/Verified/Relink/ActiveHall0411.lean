import EarlyActiveGate0338
import Mathlib.Combinatorics.Hall.Finite
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Each allowed edge includes all receiver tests, not only the label condition. -/
def activeEdge0411 {a : ℕ} (b c r : ℕ) (M : Fin a → ℕ) (i g : Fin a) : Prop :=
  i≠g ∧ finRotate a i≠g ∧
  2*activeWidth0338 M b i+1≤c-(M g+M ((finRotate a).symm g)) ∧
  (let t:=c-(M g+M ((finRotate a).symm g))
   (activeWidth0338 M b i+1)*((M i+t-1)/t)≤b-M g) ∧
  (let t:=c-(M g+M ((finRotate a).symm g))
   (((b-M g)*t : ℕ):ℤ)-((r-M g-M ((finRotate a).symm g):ℕ):ℤ)≤
      ((activeWidth0338 M b i*M i : ℕ):ℤ))

def activeNeighbours0411 {a : ℕ} (b c r : ℕ) (M : Fin a→ℕ) (i : Fin a) :
    Finset (Fin a) :=
  @Finset.filter (Fin a) (fun g=>activeEdge0411 b c r M i g)
    (fun g=>by unfold activeEdge0411; infer_instance) Finset.univ

theorem active_neighbours_iff0411 {a b c r : ℕ} (M : Fin a→ℕ) (i g : Fin a) :
    g∈activeNeighbours0411 b c r M i ↔ activeEdge0411 b c r M i g := by
  simp [activeNeighbours0411]

theorem active_hall_iff_perm0411 {a b c r : ℕ} (M : Fin a→ℕ) :
    (∀ S : Finset (Fin a), S.card≤(S.biUnion (activeNeighbours0411 b c r M)).card) ↔
      ∃ ρ : Fin a ≃ Fin a, ∀ i, activeEdge0411 b c r M i (ρ i) := by
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨f,hf,hmem⟩
    let ρ := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
    exact ⟨ρ,fun i=>(active_neighbours_iff0411 M i (f i)).mp (hmem i)⟩
  · rintro ⟨ρ,hρ⟩
    exact ⟨ρ,ρ.injective,fun i=>(active_neighbours_iff0411 M i (ρ i)).mpr (hρ i)⟩

/-- A finite Hall test for *fixed* owner counts exactly characterizes the prior
one-to-one gate. Its non-edge hypotheses preserve the full geometry budget. -/
def ActiveHallBudget0411 {a : ℕ} (b c r : ℕ) (M : Fin a→ℕ) : Prop :=
  (∑ i,M i)=r ∧
  (∀ i,activeWidth0338 M b i+1≤M i) ∧
  (∀ g,M g≤b) ∧
  (∀ g,M g+M ((finRotate a).symm g)<c) ∧
  (∀ g,b≤M g+M ((finRotate a).symm g)) ∧
  (∀ S : Finset (Fin a),S.card≤(S.biUnion (activeNeighbours0411 b c r M)).card)

theorem active_gate_iff_hall0411 {a b c r : ℕ} :
    ActivePermutationGate0338 a b c r ↔ ∃ M : Fin a→ℕ, ActiveHallBudget0411 b c r M := by
  constructor
  · rintro ⟨M,ρ,hR,hleg,hp,hm,ht,hfull,hs,hslot,hx⟩
    refine ⟨M,hR,hp,hm,ht,hfull,(active_hall_iff_perm0411 M).mpr ⟨ρ,?_⟩⟩
    intro i
    have heq:=ρ.symm_apply_apply i
    have h1:=hs (ρ i); have h2:=hslot (ρ i); have h3:=hx (ρ i)
    dsimp at h2 h3
    rw [heq] at h1 h2 h3
    exact ⟨(hleg i).1,(hleg i).2,h1,h2,h3⟩
  · rintro ⟨M,hR,hp,hm,ht,hfull,hHall⟩
    obtain ⟨ρ,hρ⟩ := (active_hall_iff_perm0411 M).mp hHall
    refine ⟨M,ρ,hR,fun i=>⟨(hρ i).1,(hρ i).2.1⟩,hp,hm,ht,hfull,?_,?_,?_⟩
    · intro g
      have h := (hρ (ρ.symm g)).2.2.1
      rwa [ρ.apply_symm_apply g] at h
    · intro g
      have h := (hρ (ρ.symm g)).2.2.2.1
      rwa [ρ.apply_symm_apply g] at h
    · intro g
      have h := (hρ (ρ.symm g)).2.2.2.2
      rwa [ρ.apply_symm_apply g] at h

#print axioms active_hall_iff_perm0411
#print axioms active_gate_iff_hall0411
end RectangularH3.Backwards107
