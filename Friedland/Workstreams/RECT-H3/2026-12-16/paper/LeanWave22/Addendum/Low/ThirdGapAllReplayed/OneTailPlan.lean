import OneTailMixedTest
import A4ManyParity
import OneTailClear
import WeightedEnd

namespace RectangularH3.OneSided.Many.Unary
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {m n : ℕ} [NeZero m]

abbrev Class (m : ℕ) := Option (Fin m)

abbrev Block : Class m → Type
  | none => Fin 2
  | some _ => Unit

instance (k : Class m) : Fintype (Block k) := by cases k <;> dsimp [Block] <;> infer_instance

def axisOf : ∀ k : Class m, Block k ↪ Bucket m
  | none => ⟨Sum.inl,Sum.inl_injective⟩
  | some j => ⟨fun _ => .inr j,fun x y _ => (Subsingleton.elim (x : Unit) (y : Unit))⟩

def kind : Bucket m → Class m := Sum.elim (fun _ => none) some

def tag : Labels (Wide m n) m → Class m := kind ∘ assignment

def weight (j : Labels (Wide m n) m) (k : Bucket m) : ℂ :=
  if j = .inl tail then k.elim (fun _ => 1) (fun _ => 0)
  else if k=assignment j then 1 else 0

theorem idx_cover (k : Bucket m) : ∃ d u, axisOf d u=k := by
  cases k with
  | inl u => exact ⟨none,u,rfl⟩
  | inr j => exact ⟨some j,(),rfl⟩

theorem assignment_mem (j : Labels (Wide m n) m) :
    assignment j ∈ Set.range (axisOf (tag j)) := by
  change assignment j ∈ Set.range (axisOf (kind (assignment j)))
  cases assignment j with
  | inl u => exact ⟨u,rfl⟩
  | inr k => exact ⟨(),rfl⟩

theorem support (j : Labels (Wide m n) m) (d : Class m) (hd : tag j=d)
    (k : Bucket m) (hk : k∉Set.range (axisOf d)) : weight j k=0 := by
  by_cases he : j = Sum.inl tail
  · subst j
    have d0 : d=none := hd.symm
    subst d
    cases k with
    | inl k => exact (hk ⟨k,rfl⟩).elim
    | inr k => simp [weight,tail]
  · by_cases hm : k=assignment j
    · exact (hk (by rw [hm,←hd]; exact assignment_mem j)).elim
    · simp [weight,hm,he]

theorem pure_of_tag (j : Labels (Wide m n) m) (k : Fin m) :
    tag j=some k → assignment j=.inr k := by
  intro h
  change kind (assignment j)=some k at h
  cases ha : assignment j with
  | inl i => simp [ha,kind] at h
  | inr i =>
    have hi : i=k := Option.some.inj (by simpa [ha,kind] using h)
    exact congrArg Sum.inr hi

theorem dep_mix (j : Labels (Wide m n) m) (k : Fin m) (hj : tag j=some k)
    (f : Block (some k) × Wide m n → ℂ) :
    Weighted.mix (fun j u => weight j (axisOf (some k) u)) j f =
      fun p => f ((),p) := by
  have he := pure_of_tag j k hj
  have hne : j≠.inl tail := fun e => by subst j; cases he
  funext p
  change (∑ u : Unit, weight j (.inr k)*f (u,p)) = f ((),p)
  simp [weight,hne,he]

theorem dep_kills (h : m≤2*n) (j : Fin m)
    (s : Option (Wide m n) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n → ℂ) (hl : Function.Injective lam) :
    Weighted.Kills wideGroup tag (fun a u => weight a (axisOf (some j) u))
      (some j) s lam (extParam h (.inr j)) := by
  intro f h₀ h₁ h₂
  suffices hF : (fun p => f ((),p))=0 by
    funext ⟨u,p⟩
    cases u
    exact congrFun hF p
  refine dep_clear h j s hs lam hl (fun p => f ((),p)) ?_ ?_ ?_
  · intro d i hi
    have ht : tag (pick d i)=some j := by simp [tag,hi,kind]
    simpa only [dep_mix _ _ ht] using h₀ d i ht
  · intro d i hi
    have ht : tag (pick d i)=some j := by simp [tag,hi,kind]
    simpa only [dep_mix _ _ ht] using h₁ d i ht
  · intro d i hi
    have ht : tag (pick d i)=some j := by simp [tag,hi,kind]
    simpa only [dep_mix _ _ ht] using h₂ d i ht

theorem mixed_at_core (u : Fin 2) (i : Fin n) (f : Block (none : Class m) × Wide m n → ℂ) :
    Weighted.mix (fun j u => weight j (axisOf none u)) (.inl (core u i)) f =
      fun p => f (u,p) := by
  funext p
  change (∑ k : Fin 2, weight (.inl (core u i)) (.inl k)*f (k,p)) = f (u,p)
  simp [weight,core,tail,assignment,ite_mul]

theorem mixed_at_tail (f : Block (none : Class m) × Wide m n → ℂ) :
    Weighted.mix (fun j u => weight j (axisOf none u)) (.inl tail) f =
      (fun p => f ((0 : Fin 2),p)) + (fun p => f ((1 : Fin 2),p)) := by
  funext p
  change (∑ k : Fin 2, weight (.inl tail) (.inl k)*f (k,p)) = f ((0 : Fin 2),p)+f ((1 : Fin 2),p)
  simp [weight,Fin.sum_univ_two]

theorem ordinary_kills (i₀ : Fin n)
    (s : Option (Wide m n) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n → ℂ) (hl : Function.Injective lam) :
    Weighted.Kills wideGroup tag (fun a u => weight a (axisOf none u))
      none s lam (mixParam i₀) := by
  intro f h₀ h₁ h₂
  let f' : Fin 2 → Wide m n → ℂ := fun u p => f (u,p)
  have hreg : regular i₀ lam f' := by
    intro u i
    refine ⟨?_,?_⟩
    · dsimp only [f']
      rw [←mixed_at_core u i f]
      exact h₀ (wideGroup (core u i)) (some (core u i)) rfl
    · dsimp only [f']
      rw [←mixed_at_core u i f]
      exact h₁ (wideGroup (core u i)) (some (core u i)) rfl
  have ht (u : Fin 2) (d : Fin m) (i : Fin n) :
      markThird (mask wideGroup d (mixParam i₀)) s (some (core u i)) (f' u)=0 := by
    dsimp only [f']
    rw [←mixed_at_core u i f]
    exact h₂ d (some (core u i)) rfl
  have hleft : markFirst (mask wideGroup 0 (mixParam i₀)) (some tail) (f' 0+f' 1)=0 := by
    dsimp only [f']
    rw [←mixed_at_tail f]
    exact h₀ 0 (some tail) rfl
  have hright : markSecond (mask wideGroup 0 (mixParam i₀)) lam (some tail) (f' 0+f' 1)=0 := by
    dsimp only [f']
    rw [←mixed_at_tail f]
    exact h₁ 0 (some tail) rfl
  have he := mix_both i₀ s hs lam hl f' hreg ht hleft hright
  funext ⟨u,p⟩
  exact congrFun (he u) p

theorem one_tail {b : ℕ} (hm : 0<m) (hn : 0<n) (h : m≤2*n)
    (hb : b=(m+2)*n+1) : GridSpan 4 b (b+m+2) (2*b+m) := by
  let P := Wide m n
  let i₀ : Fin n := ⟨0,hn⟩
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective P)
  have hcard : Fintype.card P=b := by
    rw [hb]
    simp only [P,Wide,Lot,Bucket,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_unit,add_comm 2 m]
  have hwidth : 2≤Fintype.card P := by rw [hcard,hb]; nlinarith
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  let anchor : Bucket m → Labels P m := fun k => .inl (.inl (k,i₀))
  have hanchor : Function.Injective anchor := fun _ _ e => congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj e))
  refine Weighted.grid_of_weighted hm hcard wideGroup tag weight axisOf idx_cover support
    anchor hanchor ?_ color hc s hs lam hl ?_ hw
  · intro k d
    by_cases e : d=k <;> simp [weight,anchor,tail,assignment,e]
  · intro k
    cases k with
    | none => exact Weighted.open_kills _ _ _ _ _ _ ⟨mixParam i₀,ordinary_kills i₀ s hs lam hl⟩
    | some k => exact Weighted.open_kills _ _ _ _ _ _ ⟨extParam h (.inr k),dep_kills h k s hs lam hl⟩

#print axioms one_tail
end
end RectangularH3.OneSided.Many.Unary
