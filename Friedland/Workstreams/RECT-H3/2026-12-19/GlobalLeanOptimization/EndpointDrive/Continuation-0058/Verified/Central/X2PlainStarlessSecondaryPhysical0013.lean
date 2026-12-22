import X2StarlessProjection2253
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import X2StarlessWave2253

namespace RectangularH3.X2
open LinearMap Module Submodule

variable {k B Q T I H U : Type*} [Field k] [Infinite k]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype U] [Fintype I]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "F" => (B ⊕ (Q ⊕ T))
local notation "Dom" => (F → k)

/-- No import of the old (77) module with overlapping declarations.
Use injectivity precisely on the joint ordinary/derivative span. -/
private theorem starless_stripe_map0013 {k E V D : Type*} [Field k]
    [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    (Y : E →ₗ[k] V) (ord : E) (diff : D → E)
    (hd : LinearIndependent k diff)
    (ho : ord ∉ Submodule.span k (Set.range diff))
    (hKer : Disjoint (LinearMap.ker Y) (Submodule.span k (Set.range diff) ⊔ k ∙ ord)) :
    LinearIndependent k (fun j : Option D => j.elim (Y ord) (fun d => Y (diff d))) := by
  let u : Option D → E := fun j => j.elim ord diff
  have hu : LinearIndependent k u := (linearIndependent_option (K:=k) (v:=u)).mpr ⟨hd,ho⟩
  let P := Submodule.span k (Set.range diff) ⊔ k ∙ ord
  have hup (j : Option D) : u j∈P := by
    cases j with
    | none =>
      have hle : (k ∙ ord : Submodule k E) ≤ P := le_sup_right
      exact hle (Submodule.mem_span_singleton_self ord)
    | some d =>
      have hle : Submodule.span k (Set.range diff) ≤ P := le_sup_left
      exact hle (Submodule.subset_span ⟨d,rfl⟩)
  let v : Option D → P := fun j => ⟨u j,hup j⟩
  have hv : LinearIndependent k v := hu.of_comp P.subtype
  have hf : Function.Injective (Y.comp P.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hKer (x:E) hx x.2)
  have hmap := hv.map' (Y.comp P.subtype) (LinearMap.ker_eq_bot.mpr hf)
  have he : (Y.comp P.subtype) ∘ v =
      (fun j : Option D => j.elim (Y ord) (fun d => Y (diff d))) := by
    funext j
    cases j <;> rfl
  rwa [he] at hmap

/-- The actual receiver-P kernel of the same starless owner is chosen
once, avoiding both the literal (77) wave span and each enlarged routine
stripe. No auxiliary starred vector exists or is chosen. -/
theorem x2_plain_starless_secondary_physical0013
    (Ui : Submodule k H) (P : H →ₗ[k] (I→k))
    (s : F → k) (s₀ : k) (v : U → B → k)
    (hv : LinearIndependent k v) (hsep : ∀ b : B,s (.inl b) ≠ s₀)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hRoom : Fintype.card U+1≤finrank k (I→k)) (hK : finrank k (I→k)≤finrank k Dom) :
    let lift : (B→k) → Dom := fun f => Sum.elim f (fun _ => 0)
    let W := span k (Set.range (lift ∘ v))
    let D₀ := coordinateDiagonal (slopeDiagonal0113 s s₀)
    finrank k (Dom ⧸ W) = finrank k (H ⧸ Ui) →
    ∃ F₀ : Dom→ₗ[k] H, Function.Injective F₀ ∧ Function.Surjective (P.comp F₀) ∧
      Ui ⊓ F₀.range = W.map F₀ ∧
      Disjoint (P.comp F₀).ker W ∧ Disjoint (P.comp F₀).ker (W.map D₀) ∧
      ∀ q : Q, LinearIndependent k (fun o : Option U =>
        o.elim ((P.comp F₀) (ownerCoordinate0453 (.inr (.inl q))))
          (fun j => (P.comp F₀) (ownerWave0453 (Q:=Q) (S:=T) (fun l => s (.inl l)) s₀ (v j)))) := by
  classical
  intro lift W D₀ hDim
  let wave := ownerWave0453 (Q:=Q) (S:=T) (fun l => s (.inl l)) s₀ ∘ v
  let W₀ := W.map D₀
  let o (q : Q) : Dom := ownerCoordinate0453 (.inr (.inl q))
  have hW : finrank k W≤Fintype.card U := finrank_range_le_card (R:=k) (lift ∘ v)
  have hW₀ : finrank k W₀≤Fintype.card U := (Submodule.finrank_map_le _ _).trans hW
  have hLI : LinearIndependent k wave := x2_starless_wave_independent2253 s s₀ v hv hsep
  have hR : span k (Set.range wave)≤W₀ := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ownerWave0453 _ _ (v j) ∈ W₀
    rw [x2_starless_wave_diag2253]
    exact W₀.neg_mem ⟨lift (v j),subset_span ⟨j,rfl⟩,rfl⟩
  obtain ⟨F₀,hFI,hFS,hJW,hNW,hNW₀,hN⟩ :=
    x2_starless_projection2253 Ui P W W₀ o hP hDim hK
      (hW.trans ((Nat.le_succ _).trans hRoom)) ((Nat.add_le_add_right hW₀ 1).trans hRoom)
  refine ⟨F₀,hFI,hFS,hJW,hNW,hNW₀,?_⟩
  intro q
  change LinearIndependent k (fun j : Option U =>
    j.elim ((P.comp F₀) (o q)) (fun j => (P.comp F₀) (wave j)))
  apply starless_stripe_map0013 (P.comp F₀) (o q) wave hLI
  · let ev := LinearMap.proj (R:=k) (φ:=fun _ : F => k) (.inr (.inl q))
    have hZero : span k (Set.range wave) ≤ LinearMap.ker ev := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      change ownerWave0453 _ _ (v j) (.inr (.inl q)) = 0
      simp [ownerWave0453,ownerCoordinate0453]
    intro ho
    have hh : o q (.inr (.inl q)) = 0 := hZero ho
    simp [o,ownerCoordinate0453] at hh
  · exact (hN q).mono_right (sup_le_sup hR le_rfl)

#print axioms x2_plain_starless_secondary_physical0013
end RectangularH3.X2
