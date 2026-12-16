import PacketStarChart
import PacketBinTangent

/-!
# Every corrected signal is a true transfer row

This version allows arbitrary corrected kernel vectors, not just the
moment vectors used at the individual rank witness.
-/
namespace RectangularH3.Packet.Star
open Matrix Bin

noncomputable section
variable {m r n a b c : ℕ} {t : Fin m → ℂ}
variable (L : Bin.Layout m n)
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a) (G : Groups m r) (g : Coords a)

theorem signal_mem (ht : Function.Injective t)
    (hs : ∀ l, s (G.src l) = t l) (hv : ∀ l, V (G.src l) = t l ^ L.u • g)
    (i : Fin m) (ho : ∀ l, x (G.src l) = x (G.src i)) (hf : ∀ l, f (G.src l) = f (G.src i))
    (hx : ∀ l, x (G.full l) = f (G.src i))
    (W : Matrix (Two m) (Fin n) ℂ) (hW : pile G.src G.full y * W = 0) (j : Fin n) :
    box g (signal G t L.u W y j i) (z (G.src i)) ∈ transfer x y z f s V := by
  let lab := G.src
  let w (l : Fin m) := W (.inl l) j
  have hb : box g (y (lab i)) (z (lab i)) ∈ transfer x y z f s V :=
    constant_mem fun _ _ => base_le_radial x y z _ (first_mem x y z (lab i) g)
  have hk : (pile G.src G.full y).mulVec (fun l => W l j) = 0 := by
    funext p
    exact congrArg (fun A => A p j) hW
  rw [pile_sum] at hk
  have hown : ∑ l, w l • y (lab l) ∈ ownerSpan x y (f (lab i)) := by
    rw [show ∑ l, w l • y (lab l) = _ from eq_neg_of_add_eq_zero_left hk]
    exact (ownerSpan _ _ _).neg_mem ((ownerSpan _ _ _).sum_mem fun l _ =>
      (ownerSpan _ _ _).smul_mem _ (Submodule.subset_span ⟨G.full l,hx l,rfl⟩))
  have hw : (∑ l, w l • pivot y z f (lab i) (lab l)) ∈ tangentRows x y z := by
    have h := owner_rows x y z _ (z (lab i)) hown
    rw [Submodule.mem_comap,map_sum] at h
    simp_rw [map_smul] at h
    exact h
  let p : Plan (Fin m) x f s := {
    eval := fun _ => lab i
    mid := lab
    owner := ho
    dest := hf
    slope := fun l => by
      by_cases h : l=i
      · exact Or.inl (congrArg lab h)
      exact Or.inr (by rw [hs,hs]; exact ht.ne h) }
  have hd : (∑ l, w l • drift y z s V (lab i) (lab l)) ∈ transfer x y z f s V :=
    overflow x y z f s V p w hw
  have hq : signal G t L.u W y j i =
      ∑ l, (w l * dd (t l) (t i) L.u) • y (lab l) := by
    funext u
    simp only [signal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,lab]
  rw [hq]
  change middleBox g (z (lab i)) _ ∈ _
  rw [map_sum]
  simp_rw [map_smul,mul_smul]
  change (∑ l, w l • dd (t l) (t i) L.u • box g (y (lab l)) (z (lab i))) ∈ _
  have heq (l : Fin m) :
      w l • dd (t l) (t i) L.u • box g (y (lab l)) (z (lab i)) =
        w l • drift y z s V (lab i) (lab l) +
          w l • (if l=i then dd (t i) (t i) L.u • box g (y (lab i)) (z (lab i)) else 0) :=
    (congrArg (fun v => w l • v) (dd_drift L y z s V lab g ht hs hv i l)).trans (smul_add _ _ _)
  rw [Finset.sum_congr rfl (fun l _ => heq l)]
  rw [Finset.sum_add_distrib]
  refine (transfer x y z f s V).add_mem hd ?_
  refine (transfer x y z f s V).sum_mem fun l _ =>
    (transfer x y z f s V).smul_mem _ ?_
  split
  · exact (transfer x y z f s V).smul_mem _ hb
  exact (transfer x y z f s V).zero_mem

end
#print axioms signal_mem
end RectangularH3.Packet.Star
