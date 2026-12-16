import A4ManyH
import WeightedG
import WeightedFrame
import A4TwinTransport
import A4ManyFrame
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.OneSided.Many.Weighted
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P A C D : Type*} {V : D → Type*} [∀ d, Fintype (V d)] [Fintype D] [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

/-- All m+2 receiver slots, the H test and the middle span share one chart. -/
private theorem weight_annihilator (hpos : 0<m)
    (g0 g1 h0 h1 : A) (hA : Submodule.span ℂ ({g0,g1,h0,h1} : Set A) = ⊤)
    (I : P → C) (W : Bucket m → C) (Z : Labels P m → C)
    (g : P → Fin m) (tag : Tags P D m) (weight : Weight P (Bucket m) m)
    (idx : ∀ d, V d ↪ Bucket m)
    (cover : ∀ k, ∃ d u, idx d u=k)
    (support : ∀ j d, tag j=d → ∀ k ∉ Set.range (idx d), weight j k=0)
    (lam : P → ℂ) (hLam : Function.Injective lam) (s : Option P → ℂ) (hs : Function.Injective s)
    (hG : ∀ k, Contact.Generic (Kills g tag (fun j u => weight j (idx k u)) k s lam))
    (hzMark : ∀ j, Z j - (∑ u, weight j u • W u) ∈ Submodule.span ℂ (Set.range I))
    (hTop : Submodule.span ℂ (Set.range I ∪ Set.range W) = ⊤)
    (color : P → Fin 2) (hWitness : ∃ v, HKills color s v)
    (π : C →ₗ[ℂ] (Fin 2 → ℂ)) (S : (Fin 2 → ℂ) →ₗ[ℂ] C)
    (hS : Function.RightInverse S π)
    (hz : π.ker ≤ Submodule.span ℂ (Set.range Z))
    (hI : ∀ p, π (I p) = pAxis (color p)) :
    ∃ v : SharedVar P → ℂ, ∀ F : Probes ℂ A (P → ℂ) C,
      Annihilates F (fun p => g1+lam p • g0) pAxis I →
      Annihilates F (fun j => h0+s (forget j) • h1+sharedV v (forget j) • g0) (middle g v) Z →
      F=0 := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨v,hg,hh,hspan⟩ :=
    ((Contact.generic_forall hG).and ((h_open color s hWitness).and shared_y_span)).nonempty
  refine ⟨v,?_⟩
  intro F aI aJ
  obtain ⟨G0,G1⟩ := g_mixed F I W Z tag weight idx cover support lam s hLam hs g v hg aI aJ hzMark hTop
  obtain ⟨H0,H1⟩ := h_conormal hpos F I Z lam s hs g v color hh hspan aI aJ G0 π S hS hz hI
  apply LinearMap.ext; intro a
  apply LinearMap.ext; intro b
  apply LinearMap.ext; intro c
  change F a b c=0
  have ha : a ∈ Submodule.span ℂ ({g0,g1,h0,h1} : Set A) := by rw [hA]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact G0 b c
    · exact G1 b c
    · exact H0 b c
    · exact H1 b c
  · simp
  · intro x y _ _ hx hy
    simp [hx,hy]
  · intro r x _ hx
    simp [hx]

end

noncomputable section
set_option linter.unusedSectionVars false
private theorem four_basis_span :
    Submodule.span ℂ ({axis (0 : Fin 4),axis 1,axis 2,axis 3} : Set (Fin 4 → ℂ)) = ⊤ := by
  have e : pAxis (P:=Fin 4) = axis := rfl
  rw [← e]
  suffices hs : Set.range (pAxis (P:=Fin 4)) = {pAxis 0,pAxis 1,pAxis 2,pAxis 3} by
    rw [← hs]; exact p_axis_span
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private theorem grid_of_weight_frames {b m : ℕ} {D : Type*} {V : D → Type*} [Fintype D] [∀ d, Fintype (V d)] (hpos : 0<m) {P U : Type*} [Fintype P] [DecidableEq P]
    [Fintype U] [DecidableEq U]
    (hb : Fintype.card P=b)
    (pindex : P ≃ Fin 2 ⊕ U) (jindex : Labels P m ≃ U ⊕ Bucket m)
    (g : P → Fin m) (tag : Tags P D m) (weight : Weight P (Bucket m) m)
    (idx : ∀ d, V d ↪ Bucket m)
    (cover : ∀ k, ∃ d u, idx d u=k)
    (support : ∀ j d, tag j=d → ∀ k ∉ Set.range (idx d), weight j k=0)
    (ha : ∀ k d, weight (jindex.symm (.inr k)) d=if d=k then 1 else 0)
    (color : P → Fin 2) (hc : ∀ d, color (pindex.symm (.inl d)) = d)
    (s : Option P → ℂ) (hs : Function.Injective s)
    (lam : P → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (Kills g tag (fun j u => weight j (idx k u)) k s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+m+2) (2*b+m) := by
  let I := thirdI (m:=m) pindex color
  let Z := weightedZ jindex weight
  obtain ⟨v,hv⟩ := weight_annihilator hpos (axis 0) (axis 1) (axis 2) (axis 3)
    four_basis_span I thirdW Z g tag weight idx cover support lam hl s hs hG
    (weightedMark pindex color hc jindex weight) (third_span_iw pindex color hc)
    color hWitness thirdPi thirdS third_section (weightedKer jindex weight ha) (third_i_pi pindex color)
  let L := P ⊕ Labels P m
  let x : L → Fin 4 → ℂ := Sum.elim (fun p => axis 1+lam p • axis 0)
    (fun j => axis 2+s (forget j) • axis 3+sharedV v (forget j) • axis 0)
  let y : L → P → ℂ := Sum.elim pAxis (middle g v)
  let z : L → Third U m := Sum.elim I Z
  have hr : Fintype.card L = 2*b+m := by
    simp [L,Labels,Fintype.card_sum,hb];omega
  have hz : Fintype.card (ThirdIndex U m) = b+m+2 := by
    have h := Fintype.card_congr pindex
    simp [ThirdIndex,Bucket,Fintype.card_sum,hb] at h ⊢
    omega
  exact Twin.transported_grid hb hz hr x y z (fun F h => hv F
    ⟨fun p t => h.armA (.inl p) t, fun p t => h.armB (.inl p) t, fun p t => h.armC (.inl p) t⟩
    ⟨fun j t => h.armA (.inr j) t, fun j t => h.armB (.inr j) t, fun j t => h.armC (.inr j) t⟩)

private abbrev Co {A B : Type*} (f : A → B) := {b // b ∉ Set.range f}
private noncomputable def splitAnchor {A B : Type*} (f : A → B)
    (hf : Function.Injective f) : B ≃ A ⊕ Co f := by
  classical
  exact ((Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range f))).symm

private theorem splitAnchor_head {A B : Type*} (f : A → B)
    (hf : Function.Injective f) (a : A) : (splitAnchor f hf).symm (.inl a)=f a := by
  classical
  simp [splitAnchor]

theorem grid_of_weighted {b m : ℕ} {D : Type*} {V : D → Type*} [Fintype D] [∀ d, Fintype (V d)] (hpos : 0<m) {P : Type*} [Fintype P] [DecidableEq P]
    (hb : Fintype.card P=b) (g : P → Fin m)
    (tag : Tags P D m) (weight : Weight P (Bucket m) m)
    (idx : ∀ d, V d ↪ Bucket m)
    (cover : ∀ k, ∃ d u, idx d u=k)
    (support : ∀ j d, tag j=d → ∀ k ∉ Set.range (idx d), weight j k=0)
    (anchor : Bucket m → Labels P m) (hA : Function.Injective anchor)
    (hA' : ∀ k d, weight (anchor k) d=if d=k then 1 else 0)
    (color : P → Fin 2) (hc : Function.Surjective color)
    (s : Option P → ℂ) (hs : Function.Injective s)
    (lam : P → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (Kills g tag (fun j u => weight j (idx k u)) k s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+m+2) (2*b+m) := by
  classical
  choose rep hrep using hc
  have hr : Function.Injective rep := fun a b h => by simpa only [hrep] using congrArg color h
  let pindex := splitAnchor rep hr
  let jindex' := splitAnchor anchor hA
  let U := Co rep
  let Rest := Co anchor
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype Rest := Fintype.ofFinite Rest
  have hcard : Fintype.card Rest = Fintype.card U := by
    have hp := Fintype.card_congr pindex
    have hj := Fintype.card_congr jindex'
    simp only [Labels,Bucket,Fintype.card_fin,Fintype.card_sum,hb] at hp hj
    change b = 2 + Fintype.card U at hp
    change b + m = (2 + m) + Fintype.card Rest at hj
    omega
  let e := Fintype.equivOfCardEq hcard
  let jindex : Labels P m ≃ U ⊕ Bucket m :=
    jindex'.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr e (Equiv.refl _)))
  refine grid_of_weight_frames hpos hb pindex jindex g tag weight idx cover support ?_ color ?_ s hs lam hl hG hWitness
  · intro k d
    change weight (jindex'.symm (.inl k)) d = _
    rw [splitAnchor_head]
    exact hA' k d
  · intro d
    change color ((splitAnchor rep hr).symm (.inl d)) = d
    rw [splitAnchor_head,hrep]

#print axioms grid_of_weighted
end
end RectangularH3.OneSided.Many.Weighted
