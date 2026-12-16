import FanCauchy26
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.OneSided.Many.Fan
open TailPlus (Tail Wide)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m n : ℕ} [NeZero m] {B : Type*} [Fintype B] [DecidableEq B] {T : Type*} [Fintype T] [DecidableEq T]
  {k : Bucket m} {g : Wide m n (B × Fin 2 ⊕ T) → Fin m}
  {mark : Labels (Wide m n (B × Fin 2 ⊕ T)) m → Bucket m}
  (C : Route k g mark)

theorem old_pairs (lam : Wide m n (B × Fin 2 ⊕ T) → ℂ) (hl : Function.Injective lam)
    (i : Fin n) (f : Wide m n (B × Fin 2 ⊕ T) → ℂ)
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

def pairIdx (u : Option B) (i : Fin 2) : Wide m n (B × Fin 2 ⊕ T) :=
  u.elim (.inr (.inl i)) (fun v => .inr (.inr (.inl (v,i))))

theorem who (x : Wide m n (B × Fin 2 ⊕ T)) (u : Option B) (i : Fin 2) :
    extendY C x (pairIdx u i) = if x=C.owner u then 1 else 0 := by
  cases u <;> rfl

theorem negAtPair (u v : Option B) (i : Fin 2) :
    sharedRel (mask g (g (C.owner u)) (param C)) none (pairIdx v i) =
      if v=u then -1 else 0 := by
  change -(∑ x : Wide m n (B × Fin 2 ⊕ T),
    sharedY (mask g (g (C.owner u)) (param C)) x (pairIdx v i)) = _
  rw [Finset.sum_eq_single (C.owner v)]
  · have hh : g (C.owner v)=g (C.owner u) ↔ v=u := C.diff.eq_iff
    simp [sharedY,mask,param,who,hh];split <;> simp
  · intro x _ hx
    by_cases hg : g x=g (C.owner u) <;> simp [sharedY,mask,param,who,hg,hx]
  · simp

theorem pairTail (f : Wide m n (B × Fin 2 ⊕ T) → ℂ) (hf : ∀ p, f (.inl p)=0)
    (ht : ∀ t : T, f (.inr (.inr (.inr t)))=0)
    (u : Option B) (hz : markFirst (mask g (g (C.owner u)) (param C)) none f=0) :
    f (pairIdx u 0)+f (pairIdx u 1)=0 := by
  let y := sharedRel (mask g (g (C.owner u)) (param C)) none
  have h (i : Fin 2) : y (pairIdx u i) = -1 := by
    dsimp [y];rw [negAtPair,if_pos rfl]
  have hm' : Function.Injective (pairIdx (m:=m) (n:=n) (T:=T) u) := by
    intro i j e
    cases u <;> simpa [pairIdx] using e
  have hr : (∑ i : Fin 2, y (pairIdx u i)*f (pairIdx u i))=0 := by
    refine Eq.trans (Fintype.sum_of_injective _ hm' (fun i => y (pairIdx u i)*f (pairIdx u i))
        (fun p => y p*f p) ?_ (fun _ => rfl)) hz
    rintro (p|i|⟨v,j⟩|t) he
    · rw [hf,mul_zero]
    · have hh : none ≠ u := fun e => he ⟨i,by rw [←e];rfl⟩
      have hv : y (pairIdx (none : Option B) i)=0 := by dsimp [y];rw [negAtPair,if_neg hh]
      exact mul_eq_zero_of_left hv _
    · have hh : some v ≠ u := fun e => he ⟨j,by rw [←e];rfl⟩
      have hv : y (pairIdx (some v) j)=0 := by dsimp [y];rw [negAtPair,if_neg hh]
      exact mul_eq_zero_of_left hv _
    · rw [ht,mul_zero]
  rw [Fin.sum_univ_two,h,h] at hr
  linear_combination -hr

theorem slot_clear (hmark : ∀ i : Fin n, mark (.inl (.inl (k,i)))=k)
    (s : Option (Wide m n (B × Fin 2 ⊕ T)) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n (B × Fin 2 ⊕ T) → ℂ) (hl : Function.Injective lam) :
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
  have both (u : Option B) : f (pairIdx u 0)=0 ∧ f (pairIdx u 1)=0 := by
    have hu : mark (pick (g (C.owner u)) none)=k := C.extraPair u
    have hleft := pairTail C f hf ht u (h₀ _ _ hu)
    have hright : lam (pairIdx u 0)*f (pairIdx u 0) + lam (pairIdx u 1)*f (pairIdx u 1)=0 := by
      apply pairTail C (fun j => lam j*f j) (fun j => by rw [hf j,mul_zero])
        (fun t => by rw [ht t,mul_zero]) u
      simpa [markFirst,markSecond,sharedDot,mul_assoc,mul_comm,mul_left_comm] using h₁ _ _ hu
    apply pair_kernel _ hleft hright
    intro e
    have he := hl e
    cases u <;> simp [pairIdx] at he
  funext j
  rcases j with p|i|⟨v,j⟩|t
  · exact hf p
  · fin_cases i
    · exact (both none).1
    · exact (both none).2
  · fin_cases j
    · exact (both (some v)).1
    · exact (both (some v)).2
  · exact ht t

#print axioms slot_clear
end
end RectangularH3.OneSided.Many.Fan
