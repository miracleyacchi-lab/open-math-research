import X2ActualRadoKCut1328

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I₀ J₀ I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- Install a maximal independent selection of the original basic
labels in the native physical record, also when there are fewer basic
labels than the quotient dimension. This is the intermediate rank
claimed in §8.51 before the unused nonbasic normal columns are added.
No different K is used for the exceptional owner. -/
theorem actual_rado_maximal_basic1444
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (k : ℕ) (active : G → Bool) (f : (G → ℕ) → ℕ)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hg : ∀ l∈roster,l.1≠g) (hp : ∀ l∈roster,l.1≠p) (hi : ∀ l∈roster,l.1≠i) :
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    let H0 := Submodule.span K (Set.range (R.core i j))
    let δ := finrank K ((I×J→K) ⧸ H0)
    let cap := ownerCounts0113 Sigma.fst roster
    (∀ u,active u=false → cap u=0) →
    (∑ u : G, if active u then k else 0) ≤ δ →
    (∀ s,s⊆roster → literalAugProfile0245 R i j s = f (ownerCounts0113 Sigma.fst s)) →
    (∀ u,active u=true → ∃ s : Finset (rawBasic0134 (B:=B)),
      s⊆roster ∧ (∀ l∈s,l.1=u) ∧ s.card=k ∧ δ ≤ literalAugProfile0245 R i j s) →
    ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧ s.card = min δ roster.card ∧
      ∃ A' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC,
      ∃ h' : NativePivotGuard0203 A' g p SY SZ,
      let R' := normalizedPhysicalRow0203 A' g p SY SZ h'
      let col := fun l : s => ordinary0134 (R'.donor l.val.1) (.inl l.val.2)
      R'.core i j=R.core i j ∧
      (∀ u,(A'.donor u).y=(A.donor u).y) ∧
      (∀ u,(A'.donor u).slope=(A.donor u).slope) ∧
      LinearIndependent K (H0.mkQ ∘ col) ∧
      finrank K (Submodule.span K (Set.range (H0.mkQ ∘ col))) = min δ roster.card ∧
      (δ ≤ roster.card → H0 ⊔ Submodule.span K (Set.range col) = ⊤) := by
  intro R H0 δ cap hExcluded hBudget hProfile hSat
  classical
  have hEnv (x : G→ℕ) (hx : ∀ u,x u ≤ cap u) :
      min (δ : ℤ) (∑ u : G,(x u : ℤ)) ≤ (f x : ℤ) := by
    have hh := literal_X2_hall_all_K_cut1328 R i j k active f roster
      hExcluded hBudget hProfile hSat x hx
    exact_mod_cast hh
  have hcE : min δ roster.card ≤ roster.card := min_le_right _ _
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hcE
  have hcδ : s.card ≤ δ := hc.le.trans (min_le_left δ roster.card)
  have hCap (u : G) : ownerCounts0113 Sigma.fst s u ≤ cap u :=
    Finset.card_le_card (Finset.filter_subset_filter _ hs)
  have hProf (t : Finset (rawBasic0134 (B:=B))) (ht : t⊆s) :
      (finrank K ↑(t.sup (fun l => ((freeThirdColumn0134 (J:=J) (R.freeBasicY l)).range).map H0.mkQ)) : ℤ) =
        (f (ownerCounts0113 Sigma.fst t) : ℤ) := by
    rw [← literal_profile_quotient_read0245 R i j t]
    exact_mod_cast hProfile t (ht.trans hs)
  obtain ⟨z,hlin,hSpan⟩ := x2_original_free_third_values0134 H0
    (fun l => freeThirdColumn0134 (J:=J) (R.freeBasicY l)) Sigma.fst cap
    (fun x => (f x : ℤ)) s hcδ hCap hProf hEnv
  obtain ⟨A',h',hy,hsl,hcore,hz'⟩ :=
    native_install_basic_z0245 A g p i j SY SZ h s z
      (fun l => hg l (hs l.property)) (fun l => hp l (hs l.property)) (fun l => hi l (hs l.property))
  have hCol : (fun l : s => ordinary0134
      ((normalizedPhysicalRow0203 A' g p SY SZ h').donor l.val.1) (.inl l.val.2)) =
        (fun l : s => freeThirdColumn0134 (R.freeBasicY l) (z l)) := funext hz'
  refine ⟨s,hs,hc,A',h',hcore,hy,hsl,?_,?_,?_⟩
  · rw [hCol]
    exact hlin
  · have hm := finrank_span_eq_card hlin
    rw [Fintype.card_coe, hc] at hm
    rw [hCol]
    exact hm
  · intro he
    have hf : s.card = δ := hc.trans (min_eq_left he)
    rw [hCol]
    exact hSpan hf

#print axioms actual_rado_maximal_basic1444
end RectangularH3.X2
