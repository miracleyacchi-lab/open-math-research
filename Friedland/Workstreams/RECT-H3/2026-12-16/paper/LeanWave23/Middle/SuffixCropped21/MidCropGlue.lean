import MidMaskGlue
import MidCropReceiver

/-! One genuine owner/velocity assignment for all shifted mask receivers. -/
namespace RectangularH3.Packet.Crop
open Shift AllMask
noncomputable section
variable {a b c r : ℕ}

theorem permuted (M C D A U V B u v : Fin a → ℕ) (σ μ τ : Equiv.Perm (Fin a))
    (hr : ∑ i, M i = r) (hc : 0<c) (hne : ∀ i, σ i ≠ i)
    (ha : ∀ i, Apart (τ i) (σ.symm (τ i)) (μ i) i)
    (hb : ∀ i, emit b (M i) (M (σ i)) (D i) = true)
    (hw : ∀ i, recv b c r (M (τ i)) (M (σ.symm (τ i)))
      (M (μ i)) (D (μ i)) (C (μ i)) (A i) (U i) (V i) (M i) (D i) (C i) (B i) (u i) (v i) = true) :
    GridSpan a b c r := by
  classical
  simp only [emit,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,beq_iff_eq,and_assoc] at hb
  let e : (Σ i, Fin (M i)) ≃ Fin r := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hr)
  let label : ∀ i, Fin (M i) → Fin r := fun i j => e ⟨i,j⟩
  let owner : Fin r → Fin a := fun j => (e.symm j).1
  let idx : Fin r → ℕ := fun j => (e.symm j).2.val
  let targets : Fin a → Bool → Fin a := fun i s => if s then τ i else τ (μ.symm i)
  let color : Fin r → Fin a := fun j =>
    targets (owner j) (bit (C (owner j)) (idx j))
  let level : Fin r → ℕ := fun j => j.val+r*idx j
  have hlevel : Function.Injective level := by
    intro i j he
    have hu := congrArg (fun x : ℕ => x%r) he
    simp only [level,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hu
    exact Fin.ext hu
  let P : Layout a r := ⟨owner,σ ∘ owner,color,fun _ => 0,level,hlevel⟩
  have ho (i : Fin a) (j : Fin (M i)) : owner (label i j)=i := by simp [owner,label]
  have hid (i : Fin a) (j : Fin (M i)) : idx (label i j)=j.val := by
    unfold idx label
    rw [e.symm_apply_apply]
  have hi (i : Fin a) : Function.Injective (label i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj (e.injective h)).2
  have hn {i l : Fin a} (h : i ≠ l) (x : Fin (M i)) (y : Fin (M l)) : label i x ≠ label l y :=
    fun he => h (Sigma.mk.inj (e.injective he)).1
  have hs (i : Fin a) : Crop.Supply P b c (D i) (C i) (targets i) (label i) := by
    obtain ⟨hp,hm,hd⟩ := hb i
    refine Crop.supply (label i) (label (σ i)) hp
      ((hi _).sumElim (hi _) (hn (hne i))) ?_ ?_ ?_ hm hd (fun _ _ => rfl) ?_
      (targets i) (C i) ?_
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intro j k hj
      have h' := Nat.mul_le_mul_left r (show j.val+1≤k.val from hj)
      rw [Nat.mul_succ] at h'
      have := (label i j).isLt
      simp only [P,level,Function.comp_apply,hid]
      omega
    intro j
    simp only [P,color,ho,hid]
  have hall (g : Fin a) : Nonempty (Placement P b c g) := by
    obtain ⟨i,rfl⟩ := τ.surjective g
    refine Crop.receive (Mask.independent label hi hn (ha i)) (ho _) ?_ ?_ (hs (μ i)) (hs i)
      ?_ rfl hc (hw i)
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho,σ.apply_symm_apply]
    simp [targets]
  exact grid_of_placements P (fun g => Classical.choice (hall g))

end
#print axioms permuted
end RectangularH3.Packet.Crop
