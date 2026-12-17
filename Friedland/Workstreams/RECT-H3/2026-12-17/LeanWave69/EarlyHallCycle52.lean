import EarlyHallGlue51
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The missing one- and two-sender Hall bounds for the cyclic geometry.
No construction of the exceptional residue packets is claimed here. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
variable {I J : Type*}

def cyclicAllowed (own full : I ↪ J) (i : I) (g : J) : Prop :=
  own i≠g ∧ full i≠g

theorem mem_omitted_own_full [Fintype J] (own full : I ↪ J)
    (A : Finset I) (g : J) :
    g ∈ omitted (allowed:=cyclicAllowed own full) A ↔
      ∀ i ∈ A, own i=g ∨ full i=g := by
  classical
  simp only [omitted,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_neighbours]
  constructor
  · intro h i hi
    by_cases ho : own i=g
    · exact Or.inl ho
    by_cases hf : full i=g
    · exact Or.inr hf
    exact (h ⟨i,hi,ho,hf⟩).elim
  · intro h hh
    obtain ⟨i,hi,ho,hf⟩ := hh
    exact (h i hi).elim ho hf

theorem omitted_one_card [Fintype J] (own full : I ↪ J) (i : I) :
    (omitted (allowed:=cyclicAllowed own full) {i}).card≤2 := by
  classical
  have sub' : omitted (allowed:=cyclicAllowed own full) {i} ⊆
      pairSet (own i) (full i) := by
    intro g hg
    have h := (mem_omitted_own_full own full {i} g).mp hg i (Finset.mem_singleton_self _)
    rcases h with h|h
    · simp [pairSet,h]
    · simp [pairSet,h]
  refine (Finset.card_le_card sub').trans ?_
  unfold pairSet
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem omitted_two_card [Fintype J] (own full : I ↪ J)
    (noFlip : ∀ i i', i≠i' → ¬ (full i=own i' ∧ full i'=own i))
    (i i' : I) (hne : i≠i') :
    (omitted (allowed:=cyclicAllowed own full) (pairSet i i')).card≤1 := by
  classical
  have cross (g : J) (hg : g∈omitted (allowed:=cyclicAllowed own full) (pairSet i i')) :
      (own i=g ∧ full i'=g) ∨ (full i=g ∧ own i'=g) := by
    have h := (mem_omitted_own_full own full (pairSet i i') g).mp hg
    rcases h i (by simp [pairSet]) with ho|hf <;>
      rcases h i' (by simp [pairSet]) with ho'|hf'
    · exact (hne (own.injective (ho.trans ho'.symm))).elim
    · exact Or.inl ⟨ho,hf'⟩
    · exact Or.inr ⟨hf,ho'⟩
    · exact (hne (full.injective (hf.trans hf'.symm))).elim
  apply Finset.card_le_one.mpr
  intro g hg r hr
  rcases cross g hg with ⟨ho,hf'⟩|⟨hf,ho'⟩ <;>
    rcases cross r hr with ⟨trOwn,tf'⟩|⟨tf,trOwn'⟩
  · exact ho.symm.trans trOwn
  · exact (noFlip i i' hne ⟨tf.trans trOwn'.symm,hf'.trans ho.symm⟩).elim
  · exact (noFlip i i' hne ⟨hf.trans ho'.symm,tf'.trans trOwn.symm⟩).elim
  · exact hf.symm.trans tf

/-- Rotation by one has no two-cycle when there are at least three rows. -/
theorem rotate_twice_ne {a : ℕ} (ha : 3≤a) (i : Fin a) :
    finRotate a (finRotate a i) ≠ i := by
  have : NeZero a := ⟨by omega⟩
  have hOne : (1 : Fin a).val=1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1<a by omega)]
  intro hi
  have hEq : ((i.val+1)%a+1)%a=i.val := by
    have h := congrArg Fin.val hi
    simpa only [finRotate_apply,Fin.val_add,hOne] using h
  have ht := i.isLt
  by_cases h₁ : i.val+1<a
  · rw [Nat.mod_eq_of_lt h₁] at hEq
    by_cases h₂ : i.val+1+1<a
    · rw [Nat.mod_eq_of_lt h₂] at hEq
      omega
    have hEdge : i.val+1+1=a := by omega
    rw [hEdge,Nat.mod_self] at hEq
    omega
  have hEdge : i.val+1=a := by omega
  rw [hEdge,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 1<a by omega)] at hEq
  omega

def fullSuccessor {a : ℕ} (own : I ↪ Fin a) : I ↪ Fin a :=
  own.trans (finRotate a).toEmbedding

theorem cyclic_no_flip {a : ℕ} (ha : 3≤a) (own : I ↪ Fin a) (i i' : I) :
    ¬ (fullSuccessor own i=own i' ∧ fullSuccessor own i'=own i) := by
  rintro ⟨h₁,h₂⟩
  change finRotate a (own i)=own i' at h₁
  change finRotate a (own i')=own i at h₂
  exact rotate_twice_ne ha (own i) ((congrArg (finRotate a) h₁).trans h₂)

/-- Conditional only on the exact post-residue margins from the frozen
paper. The graph-specific Hall hypotheses are discharged here. -/
theorem match_cyclic_divisible_residual [Fintype I] {a : ℕ} (ha : 3≤a)
    (own : I ↪ Fin a) (P : ℕ) (hP : 0<P)
    (S : I → ℕ) (Q : Fin a → ℕ) (s q : ℕ)
    (hSum : (∑ i, S i) = ∑ j, Q j)
    (hS : ∀ i, S i ≤ s) (hQ : ∀ j, Q j ≤ q)
    (hOneBudget : s+2*q ≤ ∑ j, Q j) (hTwoBudget : 2*s+q ≤ ∑ j, Q j)
    (hSDvd : ∀ i, P ∣ S i) (hQDvd : ∀ j, P ∣ Q j) :
    ∃ e : (Σ i, Fin (S i/P)) ≃ (Σ j, Fin (Q j/P)),
      ∀ u, cyclicAllowed own (fullSuccessor own) u.1 (e u).1 := by
  refine match_divisible_residual P hP S Q s q ?_ ?_ ?_
    hSum hS hQ hOneBudget hTwoBudget hSDvd hQDvd
  · exact two_exclusions own (fullSuccessor own)
  · exact omitted_one_card own (fullSuccessor own)
  · exact omitted_two_card own (fullSuccessor own) (fun i i' _ => cyclic_no_flip ha own i i')

#print axioms omitted_one_card
#print axioms omitted_two_card
#print axioms rotate_twice_ne
#print axioms match_cyclic_divisible_residual
end RectangularH3.EarlyTransport46
