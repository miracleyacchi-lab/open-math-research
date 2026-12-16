import JointOwners28
import TrueExit28

/-! From equal whole-plane selections of genuine movements directly
    to the numerical obstruction test. No independent geometric,
    algebraicity, simultaneous-rank or labelling assumptions. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r p d N H ρ w n q₀ a₀ : ℕ} {scale Kmax : ℝ}

theorem owner_partition28 (h : p ≤ r) : ∃ (t : Fin p ↪ Fin r) (out : Fin (r-p) ↪ Fin r),
    (Set.range out)ᶜ = Set.range t := by
  classical
  let t := Fin.castLEEmb h
  let D := (Set.range t)ᶜ
  have he : Fintype.card D = r-p := by
    unfold D
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq he).symm
  let out := e.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : D ↪ Fin r)
  refine ⟨t,out,?_⟩
  have hf : Set.range out = D := by
    ext u
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    · intro hu
      obtain ⟨j,hj⟩ := e.surjective ⟨u,hu⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  rw [hf]
  exact compl_compl _

theorem fiber_size28 (t : Fin p ↪ Fin r) (e : Fin (H+ρ) ≃ Fin p × Fin d) (l : Fin (H+ρ)) :
    d ≤ Fintype.card {j // t (e j).1 = t (e l).1} := by
  let f : Fin d → {j // t (e j).1 = t (e l).1} :=
    fun k => ⟨e.symm ((e l).1,k),by simp⟩
  have hf : Function.Injective f := by
    intro j k hj
    have he := congrArg Subtype.val hj
    exact congrArg Prod.snd (e.symm.injective he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem no_owner_plane28 (hs : Strict a b c) (hρ : 0 < ρ)
    (hp : p ≤ a) (hb : p+d ≤ b) (hsize : H+ρ = p*d)
    (hw : a+b ≤ w+d+2) (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H (expected a b c-p) ρ scale Kmax ((H+ρ)*w : ℕ))
    (hd : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = expected a b c + H))
    (i : Fin (expected a b c)) :
    ¬ Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c) d i) := by
  intro hg
  have hr := hp.trans (hs.ordered₁.trans (hs.ordered₂.trans (strict_labels28 hs)).le)
  obtain ⟨t,out,ho⟩ := owner_partition28 hr
  let e : Fin (H+ρ) ≃ Fin p × Fin d :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_prod,hsize])
  have ht (l) : t (e l).1 ∉ Set.range out := by
    change t (e l).1 ∈ (Set.range out)ᶜ
    rw [ho]
    exact Set.mem_range_self _
  apply no_true_contacts28 hs hρ out (fun l => t (e l).1) ht _ hq ha hscale hk hB hkq htest
  · apply (hd.and (joint_owners28 hs hp hb t out ho i hg)).mono
    rintro z ⟨hz,u,hu,hi⟩
    exact true_witness28 out _ z hz (fun l => u (e l).1 (e l).2)
      (fun l => hu _ _) (hi.comp e e.injective)
  · intro l
    have h := fiber_size28 t e l
    omega

#print axioms owner_partition28
#print axioms fiber_size28
#print axioms no_owner_plane28
end
end RectangularH3.FortyEight
