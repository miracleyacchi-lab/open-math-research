import CoupledNegative27
import CoupledRows27

namespace RectangularH3.OneSided.Many.Fan.Coupled
open TailPlus (Wide Tail)
open Unary (Class Block axisOf kind idx_cover)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {t n : ℕ} (C : Chart t n)

def batch : Labels (P t n) (M t) → Class (M t) := kind ∘ tag C

def weight (j : Labels (P t n) (M t)) (k : K t) : ℂ :=
  if j = .inr (zed C.f) then k.elim (fun _ => 1) (fun _ => 0)
  else if k=tag C j then 1 else 0

theorem assignment_mem (j : Labels (P t n) (M t)) :
    tag C j ∈ Set.range (axisOf (batch C j)) := by
  change tag C j ∈ Set.range (axisOf (kind (tag C j)))
  cases tag C j with
  | inl u => exact ⟨u,rfl⟩
  | inr k => exact ⟨(),rfl⟩

theorem batch_z : batch C (.inr (zed C.f))=none := by rw [batch,Function.comp_apply,tag_z]; rfl

theorem support (j : Labels (P t n) (M t)) (d : Class (M t)) (hd : batch C j=d)
    (k : K t) (hk : k∉Set.range (axisOf d)) : weight C j k=0 := by
  by_cases he : j = .inr (zed C.f)
  · subst j
    have d0 : d=none := hd.symm.trans (batch_z C)
    rw [d0] at hk
    cases k with
    | inl k => exact (hk ⟨k,rfl⟩).elim
    | inr k => simp [weight]
  · by_cases hm : k=tag C j
    · exact (hk (by rw [hm,←hd]; exact assignment_mem C j)).elim
    · simp [weight,hm,he]

theorem pure_of_batch (j : Labels (P t n) (M t)) (k : Col t) :
    batch C j=some k → tag C j=.inr k := by
  intro h
  change kind (tag C j)=some k at h
  cases ha : tag C j with
  | inl i => simp [ha,kind] at h
  | inr i =>
    have hi : i=k := Option.some.inj (by simpa [ha,kind] using h)
    exact congrArg Sum.inr hi

theorem dep_mix (j : Labels (P t n) (M t)) (k : Col t) (hj : batch C j=some k)
    (f : Block (some k) × P t n → ℂ) :
    Weighted.mix (fun j u => weight C j (axisOf (some k) u)) j f =
      fun p => f ((),p) := by
  have he := pure_of_batch C j k hj
  have hne : j≠.inr (zed C.f) := fun e => by subst j; rw [tag_z] at he; cases he
  funext p
  change (∑ u : Unit, weight C j (.inr k)*f (u,p)) = f ((),p)
  simp [weight,hne,he]

theorem dep_kills (j : Col t)
    (s : Option (P t n) → ℂ) (hs : Function.Injective s)
    (lam : DF t n) (hl : Function.Injective lam) :
    ∃ v, Weighted.Kills (g C) (batch C) (fun a u => weight C a (axisOf (some j) u))
      (some j) s lam v := by
  obtain ⟨v,hv⟩ := pure C j s hs lam hl
  refine ⟨v,?_⟩
  intro f h₀ h₁ h₂
  suffices hF : (fun p => f ((),p))=0 by
    funext ⟨u,p⟩
    cases u
    exact congrFun hF p
  refine hv (fun p => f ((),p)) ?_ ?_ ?_
  · intro d i hi
    have ht : batch C (pick d i)=some j := by simp [batch,hi,kind]
    simpa only [dep_mix C _ _ ht] using h₀ d i ht
  · intro d i hi
    have ht : batch C (pick d i)=some j := by simp [batch,hi,kind]
    simpa only [dep_mix C _ _ ht] using h₁ d i ht
  · intro d i hi
    have ht : batch C (pick d i)=some j := by simp [batch,hi,kind]
    simpa only [dep_mix C _ _ ht] using h₂ d i ht

abbrev Functionals (t n : ℕ) := Block (none : Class (M t)) × P t n → ℂ
abbrev slice (f : Functionals t n) (u : Fin 2) : DF t n := fun p => f (u,p)
abbrev mixed (j : Labels (P t n) (M t)) (f : Functionals t n) :=
  Weighted.mix (fun j u => weight C j (axisOf none u)) j f

theorem mixed_at_core (u : Fin 2) (i : Fin n) (f : Functionals t n) :
    mixed C (.inl (recv u i)) f=slice f u := by
  funext p
  change (∑ k : Fin 2, weight C (.inl (recv u i)) (.inl k)*f (k,p)) = f (u,p)
  simp [weight,tag,ite_mul]

theorem mixed_at_dedicated (x : X t) (u : Fin 2) (f : Functionals t n) :
    mixed C (.inr (live C.f (x,u))) f=slice f u := by
  funext p
  change (∑ k : Fin 2, weight C (.inr (live C.f (x,u))) (.inl k)*f (k,p)) = f (u,p)
  simp [weight,live_ne,tag_live,ite_mul]

theorem mixed_at_z (f : Functionals t n) :
    mixed C (.inr (zed C.f)) f=slice f 0+slice f 1 := by
  funext p
  change (∑ k : Fin 2, weight C (.inr (zed C.f)) (.inl k)*f (k,p)) = f ((0:Fin 2),p)+f ((1:Fin 2),p)
  simp [weight,Fin.sum_univ_two]

theorem mixed_kills (s : Option (P t n) → ℂ) (hs : Function.Injective s)
    (lam : DF t n) (hl : Function.Injective lam) :
    Weighted.Kills (g C) (batch C) (fun j u => weight C j (axisOf none u)) none s lam (par C) := by
  intro f h₀ h₁ h₂
  have H (u : Fin 2) : Seal C s lam u (slice f u) := by
    have hk (x : X t) : batch C (.inr (live C.f (x,u)))=none := by
      rw [batch,Function.comp_apply,tag_live]; rfl
    constructor
    · intro i
      rw [←mixed_at_core C u i]
      exact h₀ _ (some (recv u i)) rfl
    · intro i
      rw [←mixed_at_core C u i]
      exact (weighted _ lam _ _).symm.trans (h₁ _ (some (recv u i)) rfl)
    · intro d i
      rw [←mixed_at_core C u i]
      exact h₂ d (some (recv u i)) rfl
    · intro x
      rw [←mixed_at_dedicated C x]
      exact h₂ (live C.f (x,u)) none (hk x)
    · intro x
      rw [←mixed_at_dedicated C x]
      exact h₀ (live C.f (x,u)) none (hk x)
    · intro x
      rw [←mixed_at_dedicated C x]
      exact (weighted _ lam _ _).symm.trans (h₁ (live C.f (x,u)) none (hk x))
  have hleft : markFirst (param C (zed C.f)) none (slice f 0+slice f 1)=0 := by
    rw [←mixed_at_z C]
    exact h₀ (zed C.f) none (batch_z C)
  have hright : markSecond (param C (zed C.f)) lam none (slice f 0+slice f 1)=0 := by
    rw [←mixed_at_z C]
    exact h₁ (zed C.f) none (batch_z C)
  obtain ⟨he0,he1⟩ := clear_pair C s hs lam hl _ _ (H 0) (H 1) hleft hright
  funext ⟨u,p⟩
  change Fin 2 at u
  fin_cases u
  · exact congrFun he0 p
  · exact congrFun he1 p

#print axioms mixed_kills
#print axioms dep_kills
end
end RectangularH3.OneSided.Many.Fan.Coupled
