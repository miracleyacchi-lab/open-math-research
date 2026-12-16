import FifthFourClear

namespace RectangularH3.OneSided.Many.Fifth.Four
open TailPlus (Wide Tail)
open Unary (Class Block axisOf kind idx_cover)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ}

def batch : Labels (P n) 5 → Class 5 := kind ∘ tag

def weight (j : Labels (P n) 5) (k : K) : ℂ :=
  if j = .inr 2 then k.elim (fun _ => 1) (fun _ => 0)
  else if k=tag j then 1 else 0

theorem assignment_mem (j : Labels (P n) 5) :
    tag j ∈ Set.range (axisOf (batch j)) := by
  change tag j ∈ Set.range (axisOf (kind (tag j)))
  cases tag j with
  | inl u => exact ⟨u,rfl⟩
  | inr k => exact ⟨(),rfl⟩

theorem support (j : Labels (P n) 5) (d : Class 5) (hd : batch j=d)
    (k : K) (hk : k∉Set.range (axisOf d)) : weight j k=0 := by
  by_cases he : j = .inr 2
  · subst j
    have d0 : d=none := hd.symm
    subst d
    cases k with
    | inl k => exact (hk ⟨k,rfl⟩).elim
    | inr k => simp [weight]
  · by_cases hm : k=tag j
    · exact (hk (by rw [hm,←hd]; exact assignment_mem j)).elim
    · simp [weight,hm,he]

theorem pure_of_batch (j : Labels (P n) 5) (k : Fin 5) :
    batch j=some k → tag j=.inr k := by
  intro h
  change kind (tag j)=some k at h
  cases ha : tag j with
  | inl i => simp [ha,kind] at h
  | inr i =>
    have hi : i=k := Option.some.inj (by simpa [ha,kind] using h)
    exact congrArg Sum.inr hi

theorem dep_mix (j : Labels (P n) 5) (k : Fin 5) (hj : batch j=some k)
    (f : Block (some k) × P n → ℂ) :
    Weighted.mix (fun j u => weight j (axisOf (some k) u)) j f =
      fun p => f ((),p) := by
  have he := pure_of_batch j k hj
  have hne : j≠.inr 2 := fun e => by subst j; cases he
  funext p
  change (∑ u : Unit, weight j (.inr k)*f (u,p)) = f ((),p)
  simp [weight,hne,he]

theorem dep_kills (hn : 3≤n) (j : Fin 5)
    (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (lam : DF n) (hl : Function.Injective lam) :
    ∃ v, Weighted.Kills (g hn) batch (fun a u => weight a (axisOf (some j) u))
      (some j) s lam v := by
  obtain ⟨v,hv⟩ := pure hn j s hs lam hl
  refine ⟨v,?_⟩
  intro f h₀ h₁ h₂
  suffices hF : (fun p => f ((),p))=0 by
    funext ⟨u,p⟩
    cases u
    exact congrFun hF p
  refine hv (fun p => f ((),p)) ?_ ?_ ?_
  · intro d i hi
    have ht : batch (pick d i)=some j := by simp [batch,hi,kind]
    simpa only [dep_mix _ _ ht] using h₀ d i ht
  · intro d i hi
    have ht : batch (pick d i)=some j := by simp [batch,hi,kind]
    simpa only [dep_mix _ _ ht] using h₁ d i ht
  · intro d i hi
    have ht : batch (pick d i)=some j := by simp [batch,hi,kind]
    simpa only [dep_mix _ _ ht] using h₂ d i ht

abbrev Functionals (n : ℕ) := Block (none : Class 5) × P n → ℂ
abbrev slice (f : Functionals n) (u : Fin 2) : DF n := fun p => f (u,p)
abbrev mixed (j : Labels (P n) 5) (f : Functionals n) := Weighted.mix (fun j u => weight j (axisOf none u)) j f

theorem mixed_at_core (u : Fin 2) (i : Fin n) (f : Functionals n) :
    mixed (.inl (recv u i)) f=slice f u := by
  funext p
  change (∑ k : Fin 2, weight (.inl (recv u i)) (.inl k)*f (k,p)) = f (u,p)
  simp [weight,tag,ite_mul]

theorem mixed_at_dedicated (u : Fin 2) (f : Functionals n) :
    mixed (.inr (keep u)) f=slice f u := by
  funext p
  change (∑ k : Fin 2, weight (.inr (keep u)) (.inl k)*f (k,p)) = f (u,p)
  have ne : keep u≠2 := by fin_cases u <;> decide +kernel
  have he : tag (n:=n) (.inr (keep u))=.inl u := by fin_cases u <;> rfl
  simp [weight,ne,he,ite_mul]

theorem mixed_at_z (f : Functionals n) :
    mixed (.inr 2) f=slice f 0+slice f 1 := by
  funext p
  change (∑ k : Fin 2, weight (.inr 2) (.inl k)*f (k,p)) = f ((0:Fin 2),p)+f ((1:Fin 2),p)
  simp [weight,Fin.sum_univ_two]

theorem mixed_kills (hn : 3≤n) (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (lam : DF n) (hl : Function.Injective lam) :
    Weighted.Kills (g hn) batch (fun j u => weight j (axisOf none u)) none s lam (par hn) := by
  intro f h₀ h₁ h₂
  have H (u : Fin 2) : Seal hn s lam u (slice f u) := by
    have hk : batch (n:=n) (.inr (keep u))=none := by fin_cases u <;> rfl
    constructor
    · intro i
      rw [←mixed_at_core u i]
      exact h₀ _ (some (recv u i)) rfl
    · intro i
      rw [←mixed_at_core u i]
      exact (weighted _ lam _ _).symm.trans (h₁ _ (some (recv u i)) rfl)
    · intro d i
      rw [←mixed_at_core u i]
      exact h₂ d (some (recv u i)) rfl
    · rw [←mixed_at_dedicated]
      exact h₂ (keep u) none hk
    · rw [←mixed_at_dedicated]
      exact h₀ (keep u) none hk
    · rw [←mixed_at_dedicated]
      exact (weighted _ lam _ _).symm.trans (h₁ (keep u) none hk)
  have hleft : markFirst (param hn 2) none (slice f 0+slice f 1)=0 := by
    rw [←mixed_at_z]
    exact h₀ 2 none rfl
  have hright : markSecond (param hn 2) lam none (slice f 0+slice f 1)=0 := by
    rw [←mixed_at_z]
    exact h₁ 2 none rfl
  obtain ⟨he0,he1⟩ := clear_pair hn s hs lam hl _ _ (H 0) (H 1) hleft hright
  funext ⟨u,p⟩
  change Fin 2 at u
  fin_cases u
  · exact congrFun he0 p
  · exact congrFun he1 p

#print axioms mixed_kills
#print axioms dep_kills
end
end RectangularH3.OneSided.Many.Fifth.Four
