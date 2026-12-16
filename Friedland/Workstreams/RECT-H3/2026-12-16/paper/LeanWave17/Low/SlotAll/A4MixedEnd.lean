import A4TwinH
import A4MixedG
import A4TwinTransport
import A4MixedFrame
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.OneSided.Twin.Mixed
open scoped BigOperators
noncomputable section
variable {P A C : Type*} [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

/-- All four receiver slots, the H test and the middle span share one chart. -/
private theorem slot_annihilator
    (g0 g1 h0 h1 : A) (hA : Submodule.span ℂ ({g0,g1,h0,h1} : Set A) = ⊤)
    (I : P → C) (W : PairIdx → C) (Z : Labels P → C)
    (g : P → Fin 2) (tag : Tags P) (m : Weight P)
    (lam : P → ℂ) (hLam : Function.Injective lam) (s : Option P → ℂ) (hs : Function.Injective s)
    (hG : ∀ k, Contact.Generic (Kills g tag m k s lam))
    (hzMark : ∀ j, Z j - (∑ u, m j u • W (u,tag j)) ∈ Submodule.span ℂ (Set.range I))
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
  obtain ⟨G0,G1⟩ := g_mixed F I W Z tag m lam s hLam hs g v hg aI aJ hzMark hTop
  obtain ⟨H0,H1⟩ := h_conormal F I Z lam s hs g v color hh hspan aI aJ G0 π S hS hz hI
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

private theorem grid_of_mix_frames {b : ℕ} {P U : Type*} [Fintype P] [DecidableEq P]
    [Fintype U] [DecidableEq U]
    (hb : Fintype.card P=b)
    (pindex : P ≃ Fin 2 ⊕ U) (jindex : Labels P ≃ U ⊕ PairIdx)
    (g : P → Fin 2) (tag : Tags P) (m : Weight P)
    (ha : ∀ k, tag (jindex.symm (.inr k))=k.2)
    (hm : ∀ k d, m (jindex.symm (.inr k)) d=if d=k.1 then 1 else 0)
    (color : P → Fin 2) (hc : ∀ d, color (pindex.symm (.inl d)) = d)
    (s : Option P → ℂ) (hs : Function.Injective s)
    (lam : P → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (Kills g tag m k s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+4) (2*b+2) := by
  let I := thirdI pindex color
  let e : PairIdx ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let Z₀ := Z jindex e tag m
  have htop : Submodule.span ℂ (Set.range I ∪ Set.range (W (U:=U) e)) = ⊤ := by
    have he : Set.range (W (U:=U) e) = Set.range thirdW := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩;exact ⟨e i,rfl⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨j,rfl⟩ := e.surjective i
        exact ⟨j,rfl⟩
    rw [he]
    exact third_span_iw pindex color hc
  obtain ⟨v,hv⟩ := slot_annihilator (axis 0) (axis 1) (axis 2) (axis 3)
    four_basis_span I (W e) Z₀ g tag m lam hl s hs hG
    (Z_mark pindex color hc jindex e tag m) htop
    color hWitness thirdPi thirdS third_section (Z_ker jindex e tag m ha hm) (third_i_pi pindex color)
  let L := P ⊕ Labels P
  let x : L → Fin 4 → ℂ := Sum.elim (fun p => axis 1+lam p • axis 0)
    (fun j => axis 2+s (forget j) • axis 3+sharedV v (forget j) • axis 0)
  let y : L → P → ℂ := Sum.elim pAxis (middle g v)
  let z : L → Third U := Sum.elim I Z₀
  have hr : Fintype.card L = 2*b+2 := by
    simp [L,Labels,Fintype.card_sum,hb];omega
  have hz : Fintype.card (ThirdIndex U) = b+4 := by
    have h := Fintype.card_congr pindex
    simp [ThirdIndex,Fintype.card_sum,hb] at h ⊢
    omega
  exact transported_grid hb hz hr x y z (fun F h => hv F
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

theorem grid_of_mix {b : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (hb : Fintype.card P=b) (g : P → Fin 2)
    (tag : Tags P) (m : Weight P)
    (anchor : PairIdx → Labels P) (hA : Function.Injective anchor)
    (ha : ∀ k, tag (anchor k)=k.2)
    (hm : ∀ k d, m (anchor k) d=if d=k.1 then 1 else 0)
    (color : P → Fin 2) (hc : Function.Surjective color)
    (s : Option P → ℂ) (hs : Function.Injective s)
    (lam : P → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (Kills g tag m k s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+4) (2*b+2) := by
  classical
  choose rep hrep using hc
  have hr : Function.Injective rep := fun a b h => by simpa only [hrep] using congrArg color h
  let pindex := splitAnchor rep hr
  let jindex' := splitAnchor anchor hA
  let U := Co rep
  let V := Co anchor
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V = Fintype.card U := by
    have hp := Fintype.card_congr pindex
    have hj := Fintype.card_congr jindex'
    simp only [Labels,PairIdx,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum,hb] at hp hj
    change b = 2 + Fintype.card U at hp
    change b + 2 = 4 + Fintype.card V at hj
    omega
  let e := Fintype.equivOfCardEq hcard
  let jindex : Labels P ≃ U ⊕ PairIdx :=
    jindex'.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr e (Equiv.refl _)))
  refine grid_of_mix_frames hb pindex jindex g tag m ?_ ?_ color ?_ s hs lam hl hG hWitness
  · intro k
    change tag (jindex'.symm (.inl k)) = k.2
    rw [splitAnchor_head]
    exact ha k
  · intro k d
    change m (jindex'.symm (.inl k)) d = _
    rw [splitAnchor_head]
    exact hm k d
  · intro d
    change color ((splitAnchor rep hr).symm (.inl d)) = d
    rw [splitAnchor_head,hrep]

#print axioms grid_of_mix
end
end RectangularH3.OneSided.Twin.Mixed
