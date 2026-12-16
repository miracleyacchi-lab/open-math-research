import PacketMultiSplit
import PacketMultiChart
import PacketBinTangent

/-!
# Realizing every corrected partial signal

A single vector in the kernel of the augmented raw system is the
ordinary relation used by the transfer. The same coefficients yield
the completed divided differences, including the ordinary diagonal.
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin

noncomputable section
variable {m d r n a b c : ℕ} {t : Fin m → ℂ} {G : Family m d r}
variable {x f : ListOf r a} {s : Fin r → ℂ} {V : ListOf r a}
    {δ : Fin d → Coords a} {g : Coords a}

theorem Source.output_mem (L : Bin.Layout m n) (h : Source G t L.u x f s V δ g)
    (y : ListOf r b) (z : ListOf r c) (ht : Function.Injective t) (i : Fin m)
    (W : Relation m d n ℂ) (hW : aug G y i * W i = 0) (j : Fin n) :
    box g (output G t L.u W y j i) (z (G.src i)) ∈ transfer x y z f s V := by
  let lab := G.src
  let w (l : Fin m) := W i (.inl l) j
  have hs := h.slope
  have hv := h.motion
  have ho (l : Fin m) : x (G.src l) = x (G.src i) := h.src l i
  have hf (l : Fin m) : f (G.src l) = f (G.src i) := (h.dest l).trans (h.dest i).symm
  have hb : box g (y (lab i)) (z (lab i)) ∈ transfer x y z f s V :=
    constant_mem fun _ _ => base_le_radial x y z _ (first_mem x y z (lab i) g)
  have hw : (∑ l, w l • pivot y z f (lab i) (lab l)) ∈ tangentRows x y z :=
    h.kernel y z i (fun l => W i l j)
      (funext fun p => congrArg (fun A => A p j) hW)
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
  have hq : output G t L.u W y j i =
      ∑ l, (w l * dd (t l) (t i) L.u) • y (lab l) := by
    funext u
    simp only [output,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,lab]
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
#print axioms Source.output_mem
end RectangularH3.Packet.Multi
