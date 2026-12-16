import PacketReserve
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Unconditional arithmetic-to-grid theorem for primary-only packets

Only natural number inequalities remain as inputs to the sufficient
test below. In particular no raw labels, coefficient matrices, full
minors, genericity hypotheses or packet allocations are supplied.
The count function need not be balanced or positive.
-/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r : ℕ}

/-- At a receiver with s own, p predecessor, m active labels. -/
def PrimaryCut (b c r s p m : ℕ) : Prop :=
  b ≤ s+p ∧ p < b ∧ b ≤ m+p ∧ s+(m+p-b)+1 ≤ b ∧ s+p+m ≤ c ∧
  (b-s)*(c-s-p) ≤ r-s-p + m*(m+p-b) ∧ s+p+m ≤ r

instance (b c r s p m : ℕ) : Decidable (PrimaryCut b c r s p m) := by
  unfold PrimaryCut
  infer_instance

theorem permuted_primary (M : Fin a → ℕ) (σ : Equiv.Perm (Fin a))
    (h₁ : ∀ i, σ i ≠ i) (h₂ : ∀ i, σ (σ i) ≠ i)
    (hr : ∑ i, M i = r) (hc : 0 < c)
    (h : ∀ i, PrimaryCut b c r (M (σ (σ i))) (M (σ i)) (M i)) :
    GridSpan a b c r := by
  classical
  let e : (Σ i, Fin (M i)) ≃ Fin r := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hr)
  let label : ∀ i, Fin (M i) → Fin r := fun i j => e ⟨i,j⟩
  let owner : Fin r → Fin a := fun j => (e.symm j).1
  have ho (i : Fin a) (j : Fin (M i)) : owner (label i j) = i := by
    unfold owner label
    rw [e.symm_apply_apply]
  have hi (i : Fin a) : Function.Injective (label i) := by
    intro l j hlj
    have he : (Sigma.mk i l : Σ i, Fin (M i)) = ⟨i,j⟩ := e.injective hlj
    exact eq_of_heq (Sigma.mk.inj he).2
  have hd {i j : Fin a} (hne : i ≠ j) (u : Fin (M i)) (v : Fin (M j)) :
      label i u ≠ label j v := by
    intro he
    exact hne ((ho i u).symm.trans ((congrArg owner he).trans (ho j v)))
  let L : Layout a r := ⟨owner,σ ∘ owner,σ ∘ σ ∘ owner,fun _ => 0,Fin.val,Fin.val_injective⟩
  have hall (g : Fin a) : Nonempty (Placement L b c g) := by
    obtain ⟨k,rfl⟩ := σ.surjective g
    obtain ⟨i,rfl⟩ := σ.surjective k
    obtain ⟨hw,hp,hm,hcap,he,hroom,hcount⟩ := h i
    have hinj : Function.Injective
        (Sum.elim (label (σ (σ i))) (Sum.elim (label (σ i)) (label i))) := by
      apply (hi _).sumElim ((hi _).sumElim (hi _) (hd (h₁ i)))
      rintro u (v|v)
      · exact hd (h₁ (σ i)) u v
      exact hd (h₂ i) u v
    refine primary_receiver L (σ (σ i)) (label _) (label _) (label _) hinj
      (ho _) ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) hc hw hp hm hcap he hroom hcount
    all_goals intros; simp only [L,Function.comp_apply,ho]
  exact grid_of_placements L (fun g => Classical.choice (hall g))

theorem rotate_ne (ha : 3 ≤ a) (i : Fin a) :
    finRotate a i ≠ i ∧ finRotate a (finRotate a i) ≠ i := by
  cases a with
  | zero => omega
  | succ n =>
    have hv (j : Fin (n+1)) : (finRotate (n+1) j).val =
        if j.val = n then 0 else j.val + 1 := by
      rw [coe_finRotate]
      simp [Fin.ext_iff]
    have h := hv i
    have h' := hv (finRotate (n+1) i)
    constructor <;> intro he <;> apply_fun Fin.val at he <;> split_ifs at * <;> omega

/-- The paper's cyclic shifts +1 and +2; the resulting witness has exactly r labels. -/
theorem cyclic_primary (M : Fin a → ℕ) (ha : 3 ≤ a)
    (hr : ∑ i, M i = r) (hc : 0 < c)
    (h : ∀ i, PrimaryCut b c r
      (M (finRotate a (finRotate a i))) (M (finRotate a i)) (M i)) :
    GridSpan a b c r :=
  permuted_primary M _ (fun i => (rotate_ne ha i).1) (fun i => (rotate_ne ha i).2) hr hc h

/-- The sufficient condition is quantified only over natural counts.
A different count vector can be used if the canonical one fails. -/
def HasPrimary (a b c r : ℕ) : Prop :=
  ∃ M : Fin a → ℕ, (∑ i, M i) = r ∧ ∀ i, PrimaryCut b c r
    (M (finRotate a (finRotate a i))) (M (finRotate a i)) (M i)

theorem grid_of_primary (hs : Strict a b c) (h : HasPrimary a b c (expected a b c)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨M,hr,hp⟩ := h
  exact cyclic_primary M (by have := hs.first; omega) hr (by have := hs.ordered₂; omega) hp

end

#print axioms permuted_primary
#print axioms cyclic_primary
#print axioms grid_of_primary

end RectangularH3.Packet
