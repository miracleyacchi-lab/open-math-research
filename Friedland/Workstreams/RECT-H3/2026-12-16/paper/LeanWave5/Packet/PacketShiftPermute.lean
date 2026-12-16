import PacketShiftReceiver
import PacketDuoCycle

/-!
# Arbitrary permutation routing of two distinct donor currents

σ assigns full targets, τ assigns the secondary targets. At receiver
τ i the primary donor is μ i. Only four-label separation and arithmetic
are required; no uniformity or divisibility is assumed.
-/
namespace RectangularH3.Packet.Shift
open Duo

noncomputable section

variable {a b c r : ℕ}

def Apart (g p x y : Fin a) : Prop :=
  g ≠ p ∧ g ≠ x ∧ g ≠ y ∧ p ≠ x ∧ p ≠ y ∧ x ≠ y

theorem independent {M T U N : Fin a → ℕ} (w : ∀ i, Codes (T i) (U i) (N i) (M i))
    (label : ∀ i, Fin (M i) → Fin r) (hi : ∀ i, Function.Injective (label i))
    (hn : ∀ {i j}, i ≠ j → ∀ x y, label i x ≠ label j y)
    {g p x y : Fin a} (h : Apart g p x y) :
    Function.Injective (Sum.elim (label g)
      (Sum.elim (label p) (pull (w x) (w y) (label x) (label y)))) := by
  obtain ⟨hgp,hgx,hgy,hpx,hpy,hxy⟩ := h
  have hj := pull_inj (w:=w x) (w':=w y) (hi x) (hi y) (hn hxy)
  have hdis {v : Fin a} (h : v ≠ x) (h' : v ≠ y) (l : Fin (M v))
      (j : Labels (U x) (N x) (T y) (U y)) :
      label v l ≠ pull (w x) (w y) (label x) (label y) j := by
    rcases j with (k|k)|k
    · exact hn h _ _
    · exact hn h _ _
    exact hn h' _ _
  apply (hi _).sumElim ((hi _).sumElim hj (hdis hpx hpy))
  rintro l (j|j)
  · exact hn hgp l j
  exact hdis hgx hgy l j

theorem permuted (M T U N D : Fin a → ℕ) (σ μ τ : Equiv.Perm (Fin a))
    (hr : ∑ i, M i = r) (hc : 0 < c) (hne : ∀ i, σ i ≠ i)
    (ha : ∀ i, Apart (τ i) (σ.symm (τ i)) (μ i) i)
    (hbody : ∀ i, Body b (M i) (M (σ i)) (T i) (U i) (N i) (D i))
    (hwindow : ∀ i, Window b c r (M (τ i)) (M (σ.symm (τ i)))
      (D (μ i)) (T (μ i)) (U (μ i)) (N (μ i)) (D i) (T i) (U i)) :
    GridSpan a b c r := by
  classical
  let w : ∀ i, Codes (T i) (U i) (N i) (M i) := fun i => Fintype.equivFinOfCardEq
    (by simp only [Block,Right,Fintype.card_sum,Fintype.card_fin,(hbody i).1])
  let e : (Σ i, Fin (M i)) ≃ Fin r := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hr)
  let label : ∀ i, Fin (M i) → Fin r := fun i j => e ⟨i,j⟩
  let owner : Fin r → Fin a := fun j => (e.symm j).1
  let flag : Fin r → Bool := fun j => leading ((w (owner j)).symm (e.symm j).2)
  let center : Fin r → ℂ := fun j => centre ((w (owner j)).symm (e.symm j).2)
  let color : Fin r → Fin a := fun j =>
    if flag j then τ (owner j) else τ (μ.symm (owner j))
  let level : Fin r → ℕ := fun j => if flag j then j.val else r+j.val
  have hlevel : Function.Injective level := by
    intro i j he
    apply Fin.ext
    unfold level at he
    split_ifs at he <;> omega
  let P : Layout a r := ⟨owner,σ ∘ owner,color,center,level,hlevel⟩
  have ho (i : Fin a) (j : Fin (M i)) : owner (label i j) = i := by simp [owner,label]
  have hb (i : Fin a) (x : Block (T i) (U i) (N i)) :
      flag (label i (w i x)) = leading x := by
    unfold flag owner label
    rw [e.symm_apply_apply]
    exact congrArg leading ((w i).symm_apply_apply x)
  have hct (i : Fin a) (x : Block (T i) (U i) (N i)) :
      center (label i (w i x)) = centre x := by
    unfold center owner label
    rw [e.symm_apply_apply]
    exact congrArg centre ((w i).symm_apply_apply x)
  have hi (i : Fin a) : Function.Injective (label i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj (e.injective h)).2
  have hn {i l : Fin a} (h : i ≠ l) (x : Fin (M i)) (y : Fin (M l)) : label i x ≠ label l y :=
    fun he => h (Sigma.mk.inj (e.injective he)).1
  have hs (i : Fin a) :
      Feed P b c (D i) (τ (μ.symm i)) (τ i) (w i) (label i) := by
    obtain ⟨_,hp,hm,hd,ht,hn'⟩ := hbody i
    refine feed (w i) (label i) (label (σ i)) hp
      ((hi _).sumElim (hi _) (hn (hne i))) ?_ ?_ ?_ hm hd ht hn' (hct i) ?_ ?_
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,color,ho,hb]
    intro j l
    simp only [P,level,red,blue,hb,leading,Sum.elim_inl,Sum.elim_inr,if_true,
      Bool.false_eq_true,if_false]
    omega
  have hall (g : Fin a) : Nonempty (Placement P b c g) := by
    obtain ⟨i,rfl⟩ := τ.surjective g
    have hs' := hs (μ i)
    rw [μ.symm_apply_apply] at hs'
    refine receive (independent w label hi hn (ha i)) (ho _) ?_ ?_ hs' (hs i) hc (hwindow i)
    · intros; simp only [P,ho]
    intros; simp only [P,Function.comp_apply,ho,σ.apply_symm_apply]
  exact grid_of_placements P (fun g => Classical.choice (hall g))

end
#print axioms independent
#print axioms permuted
end RectangularH3.Packet.Shift
