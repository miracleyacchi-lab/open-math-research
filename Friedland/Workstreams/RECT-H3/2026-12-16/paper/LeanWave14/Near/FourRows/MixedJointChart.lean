import MixedPairWitness
import MixedThirdWitness
import ComboSplit

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]

def mark01 (j : MJ T) (k : Fin 2) : ℂ :=
  j.elim 0 (fun p => p.elim 1 (fun z => if z.1 = k.castSucc then 1 else 0))

def mark2 (j : MJ T) (_ : Unit) : ℂ :=
  j.elim 1 (fun p => p.elim 0 (fun z => if z.1=2 then 1 else 0))

def mixedMarks (j : MJ T) : Fin 2 ⊕ Unit → ℂ := mixedJoin mark01 mark2 j

omit [Fintype T] [DecidableEq T] [Nonempty T] in
theorem mixed_disjoint (j : MJ T) :
    (∀ k, mark01 j k=0) ∨ (∀ k, mark2 j k=0) := by
  rcases j with _ | (_ | ⟨d,i⟩)
  · exact Or.inl (fun _ => rfl)
  · exact Or.inr (fun _ => rfl)
  · fin_cases d
    · exact Or.inr (by intro k; simp [mark2])
    · exact Or.inr (by intro k; simp [mark2])
    · exact Or.inl (by intro k; fin_cases k <;> simp [mark01])

omit [Fintype T] [DecidableEq T] [Nonempty T] in
private theorem act01_0 (f : Fin 2 × MC T → ℂ) (i : T) :
    markAt mark01 (reg 0 i) f = fun p => f (0,p) := by
  funext p
  simp [markAt,mark01,reg,Fin.sum_univ_two]

omit [Fintype T] [DecidableEq T] [Nonempty T] in
private theorem act01_1 (f : Fin 2 × MC T → ℂ) (i : T) :
    markAt mark01 (reg 1 i) f = fun p => f (1,p) := by
  funext p
  simp [markAt,mark01,reg,Fin.sum_univ_two]

omit [Fintype T] [DecidableEq T] [Nonempty T] in
private theorem act01_extra (f : Fin 2 × MC T → ℂ) :
    markAt mark01 extra f = (fun p => f (0,p)) + (fun p => f (1,p)) := by
  funext p
  simp [markAt,mark01,extra,Fin.sum_univ_two]

omit [Fintype T] [DecidableEq T] [Nonempty T] in
private theorem act2_reg (f : Unit × MC T → ℂ) (i : T) :
    markAt mark2 (reg 2 i) f = fun p => f ((),p) := by
  funext p
  simp [markAt,mark2,reg]

omit [Fintype T] [DecidableEq T] [Nonempty T] in
private theorem act2_spare (f : Unit × MC T → ℂ) :
    markAt mark2 spare f = fun p => f ((),p) := by
  funext p
  simp [markAt,mark2,spare]

theorem mixed_two_piece_witnesses (s : MJ T → ℂ) (hs : Function.Injective s)
    (lam : MC T → ℂ) (hlam : Function.Injective lam)
    (hM : IsUnit (mixedM s 0)) (hN : IsUnit (mixedM s 1)) :
    Contact.Generic (ComboKills mixedMarks s lam) := by
  obtain ⟨i₀,hi₀⟩ := mixed_pair_local s hs lam hlam hM hN
  apply split_combo_open mark01 mark2 mixed_disjoint s lam
  · refine ⟨embedPar (pairMY i₀) pairMV,?_⟩
    intro f hf₀ hf₁ hf₂
    obtain ⟨ha,hb⟩ := hi₀ (fun p => f (0,p)) (fun p => f (1,p))
      (fun i => by simpa only [act01_0] using hf₀ (reg 0 i))
      (fun i => by simpa only [act01_0] using hf₁ (reg 0 i))
      (fun i => by simpa only [act01_0] using hf₂ (reg 0 i))
      (fun i => by simpa only [act01_1] using hf₀ (reg 1 i))
      (fun i => by simpa only [act01_1] using hf₁ (reg 1 i))
      (fun i => by simpa only [act01_1] using hf₂ (reg 1 i))
      (by simpa only [act01_extra] using hf₀ extra)
      (by simpa only [act01_extra] using hf₁ extra)
    funext ⟨d,p⟩
    fin_cases d
    · exact congrFun ha p
    · exact congrFun hb p
  · refine ⟨embedPar thirdMY thirdMV,?_⟩
    intro f h0 h1 hD
    have hf := mixed_third_local s hs lam (fun p => f ((),p)) hlam
      (fun i => by simpa only [act2_reg] using h0 (reg 2 i))
      (fun i => by simpa only [act2_reg] using h1 (reg 2 i))
      (by simpa only [act2_spare] using h0 spare)
      (fun i => by simpa only [act2_reg] using hD (reg 2 i))
    funext ⟨⟨⟩,p⟩
    exact congrFun hf p

omit [Nonempty T] in
theorem mixed_slope_layout (base : MC T → ℂ) (hb : Function.Injective base) :
    ∃ s : MJ T → ℂ, Function.Injective s ∧ IsUnit (mixedM s 0) ∧ IsUnit (mixedM s 1) := by
  classical
  let u (i : T) := base (some (2,i))
  let v₀ (i : T) := base (some (0,i))
  let v₁ (i : T) := base (some (1,i))
  have hu : Function.Injective u := fun _ _ h => congrArg Prod.snd (Option.some.inj (hb h))
  have hv₀ : Function.Injective v₀ := fun _ _ h => congrArg Prod.snd (Option.some.inj (hb h))
  have hv₁ : Function.Injective v₁ := fun _ _ h => congrArg Prod.snd (Option.some.inj (hb h))
  have hd₀ (j i : T) : u j≠v₀ i := fun h =>
    (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst (Option.some.inj (hb h)))
  have hd₁ (j i : T) : u j≠v₁ i := fun h =>
    (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst (Option.some.inj (hb h)))
  obtain ⟨z,hz,_,_,hM,hN⟩ := exists_double_corrected_slope u v₀ v₁ hu hv₀ hv₁ hd₀ hd₁
    (Finset.univ.image base)
  let s (j : MJ T) := j.elim z base
  refine ⟨s,?_,hM,hN⟩
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (hz (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h.symm⟩)).elim
  · exact (hz (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h⟩)).elim
  · exact congrArg some (hb h)

#print axioms mixed_two_piece_witnesses
#print axioms mixed_slope_layout
end
end RectangularH3.OneSided
