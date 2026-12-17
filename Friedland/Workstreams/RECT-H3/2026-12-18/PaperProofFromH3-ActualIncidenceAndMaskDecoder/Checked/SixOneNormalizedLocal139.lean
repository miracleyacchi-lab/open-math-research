import SixOneNormalizedSource139

/-! Specialize the single-source monomial realization to the actual two
literal placements for every odd-receiver remainder. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {K ell p : ℕ}

theorem source_layout_offset_eq_rootRow (s w : ℕ) (h : s+w≤K)
    (t : F) (z : Fin ell → F) (x : Cols F K ell) :
    sourceEval (layoutY (colOffset s w h) 0 t) z x =
      rootRow t z (colPoly s w h x) := by
  simp only [sourceEval_apply,layoutY_pair,rootRow_apply,colPoly_eval,monomialBin,Nat.zero_add]

theorem layoutPair_contiguous (s₀ s₁ w₀ w₁ : ℕ) (h₀ : s₀+w₀≤K) (h₁ : s₁+w₁≤K)
    (t : Fin p → F) (z : Fin p → Fin ell → F) :
    layoutPair (colOffset s₀ w₀ h₀) (colOffset s₁ w₁ h₁) t z =
      (LinearMap.pi (fun i => (rootRow (t i) (z i)).comp (colPoly s₀ w₀ h₀))).prod
      (LinearMap.pi (fun i => (rootRow (t i) (z i)).comp (colPoly s₁ w₁ h₁))) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> funext i
  · exact source_layout_offset_eq_rootRow s₀ w₀ h₀ (t i) (z i) x
  · exact source_layout_offset_eq_rootRow s₁ w₁ h₁ (t i) (z i) x

theorem layoutPair_shared (q : ℕ) (long : Bool) (h : q+secondWidth q long≤K)
    (t : Fin p → F) (z : Fin p → Fin ell → F) :
    layoutPair (colOffset 0 (q+1) (by unfold secondWidth at h; split at h <;> omega))
      (colOffset q (secondWidth q long) h) t z =
        twoPlacedTests q long h t z := by
  rw [layoutPair_contiguous]
  rfl


theorem layoutPair_disjoint (q : ℕ) (h : q+q≤K)
    (t : Fin p → F) (z : Fin p → Fin ell → F) :
    layoutPair (colOffset 0 q (by omega)) (colOffset q q h) t z =
      disjointPlacedTests q h t z := by
  rw [layoutPair_contiguous]
  rfl

def SomeNormalizedReceiver (K ell p : ℕ) : Prop :=
  ∃ (t : Fin p → ℂ) (z : Fin p → Fin ell → ℂ)
    (Y : Fin p → Fin K → ℂ) (w : Fin p → ℂ) (power : ℕ),
      Function.Injective t ∧ (∀ i,t i≠0) ∧ (∑ i,w i)=0 ∧ w≠0 ∧
        Function.Surjective (sourcePair t w power Y z)

variable [NeZero ell]

theorem normalized_source_local_from_roster (q : ℕ) (v : Fin ell) (h₆ : 6≤ell)
    (hq : 2≤q) (hbudget : 2*(ell*q+v.val)≤K*ell) (hR : ChosenRootRoster v q) :
    SomeNormalizedReceiver K ell (ell*q+v.val) := by
  have hq₀ : 0<q := by omega
  have hle := Nat.mul_le_mul_right q h₆
  by_cases hv : v.val=0
  · let h := placed_div_fits q v hv hbudget
    obtain ⟨t,z,ht,ht0,hs⟩ := paired_lit_div_surj q v hq₀ hv hbudget hR
    let J₀ : Fin q → Fin K := colOffset 0 q (by have hh : q+q≤K := h; omega)
    let J₁ : Fin q → Fin K := colOffset q q h
    have hL : Function.Surjective (layoutPair J₀ J₁ t z) := by
      simpa only [J₀,J₁,layoutPair_disjoint] using hs
    have hmark : 0<q+q-1 := by omega
    have hp : q+2*q-2<ell*q+v.val := by omega
    obtain ⟨η,w,_,hsum,hw,hsurj⟩ :=
      normalized_source_surj_of_layout hq₀ hq₀ hmark hp J₀ J₁ t z ht hL
    exact ⟨t,z,sourceY J₀ J₁ η t,w,q,ht,ht0,hsum,hw,hsurj⟩
  · have hv₀ : 0<v.val := by omega
    let long := placedLong v
    let W := secondWidth q long
    let h := placed_underfull_fits q v hv₀ hbudget
    obtain ⟨t,z,ht,ht0,hs⟩ := paired_lit_surj q v hq₀ hv₀ hbudget hR
    have hW : q+1≤W ∧ W≤q+2 := by unfold W secondWidth; split <;> omega
    let J₀ : Fin (q+1) → Fin K := colOffset 0 (q+1) (by have hh := h; change q+W≤K at hh; omega)
    let J₁ : Fin W → Fin K := colOffset q W h
    have hL : Function.Surjective (layoutPair J₀ J₁ t z) := by
      simpa only [J₀,J₁,W,long,layoutPair_shared] using hs
    have hmark : 0<q+1+W-1 := by omega
    have hp : q+1+2*W-2<ell*q+v.val := by omega
    obtain ⟨η,w,_,hsum,hw,hsurj⟩ :=
      normalized_source_surj_of_layout (by omega) (by omega) hmark hp J₀ J₁ t z ht hL
    exact ⟨t,z,sourceY J₀ J₁ η t,w,W,ht,ht0,hsum,hw,hsurj⟩

theorem six_one_normalized_local {p : ℕ} (hℓ : ell=6 ∨ ell=7)
    (hq : 2≤p/ell) (hbudget : 2*p≤K*ell) : SomeNormalizedReceiver K ell p := by
  let q := p/ell
  let v : Fin ell := ⟨p%ell,Nat.mod_lt _ (NeZero.pos _)⟩
  have hE : ell*q+v.val=p := by
    change ell*(p/ell)+p%ell=p
    rw [Nat.add_comm,Nat.mod_add_div]
  have h₆ : 6≤ell := by omega
  have hR : ChosenRootRoster v q := by
    rcases hℓ with rfl|rfl
    · exact six_one_roster_six v (by omega)
    · exact six_one_roster_seven v (by omega)
  have hb : 2*(ell*q+v.val)≤K*ell := by rwa [hE]
  exact hE ▸ normalized_source_local_from_roster q v h₆ hq hb hR

#print axioms source_layout_offset_eq_rootRow
#print axioms normalized_source_local_from_roster
#print axioms six_one_normalized_local
end
end RectangularH3.FirstAxes.SixOne
