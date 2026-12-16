import PacketStarLabels

/-!
# What a full incoming source supplies in the common transfer space

For the middle direction use one single full-source pivot for every
source label, plus the ordinary rows of the target. Spark is used only
after the raw charts have been intersected.
-/
namespace RectangularH3.Packet.Star
open Matrix

noncomputable section
variable {m r a b c : ℕ}
variable (G : Groups m r) (t : Fin m → ℂ) (u : ℕ)
    (x f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a) (g : Coords a)

structure Aligned : Prop where
  part : ∀ l, x (G.part l) = g
  src : ∀ l i, x (G.src l) = x (G.src i)
  full : ∀ l i, x (G.full l) = x (G.full i)
  link : ∀ l i, x (G.full l) = f (G.src i)
  dest : ∀ l, f (G.full l) = g
  slope : ∀ l, s (G.src l) = t l
  slopeFull : ∀ l, s (G.full l) = t l
  motion : ∀ l, V (G.src l) = t l ^ u • g

variable {G t u x f s V g} (y : ListOf r b) (z : ListOf r c)

theorem base_transfer : tangentRows x y z ≤ transfer x y z f s V := by
  intro p hp
  exact constant_mem fun _ _ => base_le_radial _ _ _ _ hp

theorem Aligned.full_row (h : Aligned G t u x f s V g) (ht : Function.Injective t)
    (i l : Fin m) : box g (y (G.full l)) (z (G.full i)) ∈ transfer x y z f s V := by
  have hd : f (G.full l) = f (G.full i) := (h.dest l).trans (h.dest i).symm
  have hs : G.full l = G.full i ∨ s (G.full l) ≠ s (G.full i) := by
    by_cases he : l=i
    · exact .inl (congrArg G.full he)
    exact .inr (by rw [h.slopeFull,h.slopeFull]; exact ht.ne he)
  have hp : pivot y z f (G.full i) (G.full l) ∈ transfer x y z f s V :=
    leading_mem (w:=drift y z s V (G.full i) (G.full l)) fun θ _ =>
      normalized_radial x y z f s V _ _ (h.full l i) hd hs θ
  rwa [pivot,h.dest] at hp

theorem Aligned.middle (h : Aligned G t u x f s V g)
    (ht : Function.Injective t) (hh : Function.Injective G.triple)
    (hb : b≤m+m) (hy : Spark (Matrix.of y)) (i : Two m) (v : Coords b) :
    box g v (z (Sum.elim G.part G.full i)) ∈ transfer x y z f s V := by
  cases i with
  | inl i =>
    rw [Sum.elim_inl,← h.part i]
    exact base_transfer y z (middle_mem _ _ _ _ _)
  | inr i =>
    rw [Sum.elim_inr]
    let l := Sum.elim G.part G.full
    have hl : Function.Injective l := fun j k he =>
      Sum.inl.inj (hh (a₁:=.inl j) (a₂:=.inl k) he)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin b) ≤ Fintype.card (Two m) by
        simpa only [Two,Fintype.card_sum,Fintype.card_fin] using hb)
    let ι : Fin b ↪ Fin r := ⟨l ∘ e,hl.comp e.injective⟩
    obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr (hy ι) v
    have he : ∑ j, w j • y (l (e j)) = v := by
      funext p
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact congrFun hw p
    rw [← he]
    change middleBox g (z (G.full i)) _ ∈ _
    rw [map_sum]
    simp_rw [map_smul]
    refine (transfer x y z f s V).sum_mem fun j _ =>
      (transfer x y z f s V).smul_mem _ ?_
    change box g (y (l (e j))) (z (G.full i)) ∈ _
    cases e j with
    | inl p =>
      rw [← h.part p]
      exact base_transfer y z (last_mem x y z (G.part p) _)
    | inr p => exact h.full_row y z ht i p

end
#print axioms Aligned.middle
end RectangularH3.Packet.Star
