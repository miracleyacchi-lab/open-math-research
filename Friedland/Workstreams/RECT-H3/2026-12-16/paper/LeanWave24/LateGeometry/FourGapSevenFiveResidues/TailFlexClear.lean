import TailFlexCauchy

namespace RectangularH3.OneSided.Many.TailFlex
open TailPlus (Tail Wide)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m n : ℕ} [NeZero m] {T : Type*} [Fintype T] [DecidableEq T]
  {h : m ≤ 2*n} {k : Bucket m} {g : Wide m n T → Fin m}
  {mark : Labels (Wide m n T) m → Bucket m}
  (C : Route h k g mark)
  (hg : ∀ i, g (.inl i) = group i)

theorem old_pairs (lam : Wide m n T → ℂ) (hl : Function.Injective lam)
    (i : Fin n) (f : Wide m n T → ℂ)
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

private theorem negAtPair (j : Fin 2) :
    sharedRel (mask g (g C.owner) (param C)) none (.inr (.inl j)) = -1 := by
  change -(∑ i : Wide m n T, sharedY (mask g (g C.owner) (param C)) i (.inr (.inl j))) = -1
  rw [Finset.sum_eq_single C.owner]
  · simp [sharedY,mask,param,extendY]
  · intro i _ hi
    by_cases hg : g i=g C.owner <;> simp [sharedY,mask,param,extendY,hg,hi]
  · simp

theorem pairTail (f : Wide m n T → ℂ) (hf : ∀ p, f (.inl p)=0)
    (ht : ∀ t : T, f (.inr (.inr t))=0)
    (hz : markFirst (mask g (g C.owner) (param C)) C.extra f=0) :
    f (.inr (.inl 0))+f (.inr (.inl 1))=0 := by
  have hb : ∃ w : ℂ, w≠0 ∧ ∀ j : Fin 2,
      sharedRel (mask g (g C.owner) (param C)) C.extra (.inr (.inl j)) = w := by
    rcases C.extraKind with he|he
    · refine ⟨1,one_ne_zero,fun j => ?_⟩
      rw [he,rowY,if_pos rfl]
      simp [extendY]
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,fun j => he ▸ negAtPair C j⟩
  obtain ⟨w,hw,he⟩ := hb
  unfold markFirst sharedDot at hz
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hz
  simp only [hf,ht,mul_zero,Finset.sum_const_zero,zero_add,add_zero,he,Fin.sum_univ_two] at hz
  have hx : w*(f (.inr (.inl 0))+f (.inr (.inl 1)))=0 := by
    rw [mul_add,hz]
  exact (mul_eq_zero.mp hx).resolve_left hw

include hg in
theorem slot_clear (hmark : ∀ i : Fin n, mark (.inl (.inl (k,i)))=k)
    (s : Option (Wide m n T) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n T → ℂ) (hl : Function.Injective lam) :
    SlotClears g mark k s lam (param C) := by
  intro f h₀ h₁ h₂
  have h₂₀ (d : Fin m) (i : Fin n) :
      markThird (mask g d (param C)) s (orig C i) f=0 :=
    h₂ d (orig C i) (hmark i)
  have h₂₁ (t : T) : markThird (mask g (C.color t) (param C)) s C.extra f=0 :=
    h₂ (C.color t) C.extra (C.extraMarked t)
  have long (t : T) := solve_long C hg s hs f h₂₀ h₂₁ t
  have ht (t : T) : f (.inr (.inr t))=0 := (long t).2
  have hinner (d : Fin m) (i : Fin n) : f (.inl (.inr d,i))=0 := by
    by_cases hd : d∈Set.range C.color
    · obtain ⟨t,rfl⟩ := hd
      exact (long t).1 i
    · exact solve_short C hg s hs f h₂₀ d hd i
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
  have hleft := pairTail C f hf ht (h₀ _ _ C.extraPair)
  have hright : lam (.inr (.inl 0))*f (.inr (.inl 0)) +
      lam (.inr (.inl 1))*f (.inr (.inl 1))=0 := by
    apply pairTail C (fun j => lam j*f j) (fun j => by rw [hf j,mul_zero])
      (fun t => by rw [ht t,mul_zero])
    simpa [markFirst,markSecond,sharedDot,mul_assoc,mul_comm,mul_left_comm] using
      h₁ _ _ C.extraPair
  have hne : lam (.inr (.inl 0)) ≠ lam (.inr (.inl 1)) := fun e =>
    (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (Sum.inr.inj (hl e)))
  obtain ⟨ha,hb⟩ := pair_kernel hne hleft hright
  funext j
  cases j with
  | inl j => exact hf j
  | inr j =>
    cases j with
    | inl j => fin_cases j
               · exact ha
               · exact hb
    | inr t => exact ht t

#print axioms slot_clear
end
end RectangularH3.OneSided.Many.TailFlex
