import TwinTailCauchy
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.OneSided.Many.TwinTail
open TailPlus (Tail Wide)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m n : ℕ} [NeZero m] {T : Type*} [Fintype T] [DecidableEq T]
  {k : Bucket m} {g : Wide m n (Fin 2 ⊕ T) → Fin m}
  {mark : Labels (Wide m n (Fin 2 ⊕ T)) m → Bucket m}
  (C : Route k g mark)

theorem old_pairs (lam : Wide m n (Fin 2 ⊕ T) → ℂ) (hl : Function.Injective lam)
    (i : Fin n) (f : Wide m n (Fin 2 ⊕ T) → ℂ)
    (h₁ : markFirst (mask g (g (.inl (k,i))) (param C)) (orig C i) f = 0)
    (h₂ : markSecond (mask g (g (.inl (k,i))) (param C)) lam (orig C i) f = 0) :
    f (.inl (.inl 0,i)) = 0 ∧ f (.inl (.inl 1,i)) = 0 := by
  have hy : sharedRel (mask g (g (.inl (k,i))) (param C)) (orig C i) =
      pAxis (.inl (.inl 0,i)) + pAxis (.inl (.inl 1,i)) := by
    rw [orig,rowY,if_pos rfl,recvY]
  have hx : f (.inl (.inl 0,i)) + f (.inl (.inl 1,i)) = 0 := by
    simpa [markFirst,hy,sharedDot,pAxis,add_mul,ite_mul,Finset.sum_add_distrib] using h₁
  have hz : lam (.inl (.inl 0,i)) * f (.inl (.inl 0,i)) +
      lam (.inl (.inl 1,i)) * f (.inl (.inl 1,i)) = 0 := by
    simpa [markSecond,hy,sharedDot,pAxis,mul_add,add_mul,mul_ite,ite_mul,
      Finset.sum_add_distrib] using h₂
  apply pair_kernel _ hx hz
  intro he
  exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (congrArg Prod.fst (Sum.inl.inj (hl he))))

def pairIdx (u i : Fin 2) : Wide m n (Fin 2 ⊕ T) :=
  if u=0 then .inr (.inl i) else .inr (.inr (.inl i))

def who (u : Fin 2) := if u=0 then C.owner else C.other

theorem negAtPair (u v j : Fin 2) :
    sharedRel (mask g (g (who C u)) (param C)) none (pairIdx v j) =
      if v=u then -1 else 0 := by
  change -(∑ i : Wide m n (Fin 2 ⊕ T), sharedY (mask g (g (who C u)) (param C)) i (pairIdx v j)) = _
  rw [Finset.sum_eq_single (who C v)]
  · fin_cases u <;> fin_cases v <;>
      simp [sharedY,mask,param,extendY,pairIdx,who,C.diff,Ne.symm C.diff]
  · intro i _ hi
    fin_cases v <;> simp [who] at hi <;>
      by_cases hg : g i=g (who C u) <;> simp [sharedY,mask,param,extendY,pairIdx,hg,hi]
  · simp

theorem pairTail (f : Wide m n (Fin 2 ⊕ T) → ℂ) (hf : ∀ p, f (.inl p)=0)
    (ht : ∀ t : T, f (.inr (.inr (.inr t)))=0)
    (u : Fin 2) (hz : markFirst (mask g (g (who C u)) (param C)) none f=0) :
    f (pairIdx u 0)+f (pairIdx u 1)=0 := by
  have hA (j : Fin 2) : sharedRel (mask g (g (who C u)) (param C)) none (.inr (.inl j)) =
      if (0:Fin 2)=u then -1 else 0 := negAtPair C u 0 j
  have hB (j : Fin 2) : sharedRel (mask g (g (who C u)) (param C)) none (.inr (.inr (.inl j))) =
      if (1:Fin 2)=u then -1 else 0 := negAtPair C u 1 j
  unfold markFirst sharedDot at hz
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type] at hz
  simp only [hf,ht,mul_zero,Finset.sum_const_zero,zero_add,add_zero,hA,hB,Fin.sum_univ_two] at hz
  fin_cases u <;> simp [pairIdx] at hz ⊢ <;> linear_combination -hz

theorem slot_clear (hmark : ∀ i : Fin n, mark (.inl (.inl (k,i)))=k)
    (s : Option (Wide m n (Fin 2 ⊕ T)) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n (Fin 2 ⊕ T) → ℂ) (hl : Function.Injective lam) :
    SlotClears g mark k s lam (param C) := by
  intro f h₀ h₁ h₂
  have h₂₀ (d : Fin m) (i : Fin n) :
      markThird (mask g d (param C)) s (orig C i) f=0 :=
    h₂ d (orig C i) (hmark i)
  have h₂₁ (t : T) : markThird (mask g (C.color t) (param C)) s none f=0 :=
    h₂ (C.color t) none (C.extraMarked t)
  have long (t : T) := solve_long C s hs f h₂₀ h₂₁ t
  have ht (t : T) : f (.inr (.inr (.inr t)))=0 := (long t).2
  have hinner (d : Fin m) (i : Fin n) : f (.inl (.inr d,i))=0 := by
    by_cases hd : d∈Set.range C.color
    · obtain ⟨t,rfl⟩ := hd
      exact (long t).1 i
    · exact solve_short C s hs f h₂₀ d hd i
  have hf (p : Lot m n) : f (.inl p)=0 := by
    obtain ⟨k',i⟩ := p
    cases k' with
    | inl x =>
      have hp := old_pairs C lam hl i f
        (h₀ (g (.inl (k,i))) (orig C i) (hmark i))
        (h₁ (g (.inl (k,i))) (orig C i) (hmark i))
      fin_cases x
      · exact hp.1
      · exact hp.2
    | inr d => exact hinner d i
  have both (u : Fin 2) : f (pairIdx u 0)=0 ∧ f (pairIdx u 1)=0 := by
    have hu : mark (pick (g (who C u)) none)=k := by
      unfold who
      split
      · exact C.extraPair
      · exact C.otherPair
    have hleft := pairTail C f hf ht u (h₀ _ _ hu)
    have hright : lam (pairIdx u 0)*f (pairIdx u 0) + lam (pairIdx u 1)*f (pairIdx u 1)=0 := by
      apply pairTail C (fun j => lam j*f j) (fun j => by rw [hf j,mul_zero])
        (fun t => by rw [ht t,mul_zero]) u
      simpa [markFirst,markSecond,sharedDot,mul_assoc,mul_comm,mul_left_comm] using h₁ _ _ hu
    apply pair_kernel _ hleft hright
    intro e
    have he := hl e
    fin_cases u <;> simp [pairIdx] at he
  funext j
  cases j with
  | inl j => exact hf j
  | inr j =>
    cases j with
    | inl j =>
      fin_cases j
      · exact (both 0).1
      · exact (both 0).2
    | inr j =>
      cases j with
      | inl j =>
        fin_cases j
        · exact (both 1).1
        · exact (both 1).2
      | inr t => exact ht t

#print axioms slot_clear
end
end RectangularH3.OneSided.Many.TwinTail
