import PacketBinBlocks
import PacketCharges

/-!
# G49A normalized tests in the actual two-stage tangent limit

For any common labels with an actual full-pivot relation, the test
for the monomial velocity is a sum of the true overflow and an ordinary
first-leg row. The sum includes the diagonal, which is never divided by
a vanishing node difference.
-/
namespace RectangularH3.Packet.Bin

noncomputable section
variable {m n a b c r : ℕ} {t : Fin m → ℂ}
variable (L : Layout m n) (M : Markers t)
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a) (lab : Fin m → Fin r) (g : Coords a)

theorem dd_drift (ht : Function.Injective t)
    (hs : ∀ l, s (lab l) = t l) (hv : ∀ l, V (lab l) = t l ^ L.u • g)
    (i l : Fin m) :
    dd (t l) (t i) L.u • box g (y (lab l)) (z (lab i)) =
      drift y z s V (lab i) (lab l) +
      (if l=i then dd (t i) (t i) L.u • box g (y (lab i)) (z (lab i)) else 0) := by
  by_cases h : l=i
  · subst l
    simp [drift]
  rw [if_neg h,add_zero,dd_ne (ht.ne h)]
  unfold drift
  rw [hs,hs,hv,hv,← sub_smul,box_smul,smul_smul,div_eq_mul_inv,mul_comm]

theorem test_mem (ht : Function.Injective t)
    (hs : ∀ l, s (lab l) = t l) (hv : ∀ l, V (lab l) = t l ^ L.u • g)
    (i : Fin m) (ho : ∀ l, x (lab l) = x (lab i)) (hf : ∀ l, f (lab l) = f (lab i))
    (j : Fin n) (hw : j ≠ L.ord →
      (∑ l, moments t M.weights (L.A j) l • pivot y z f (lab i) (lab l)) ∈ tangentRows x y z) :
    box g (fun p => test L M j i (fun l => y (lab l) p)) (z (lab i)) ∈
      transfer x y z f s V := by
  have hb : box g (y (lab i)) (z (lab i)) ∈ transfer x y z f s V :=
    constant_mem fun _ _ => base_le_radial x y z _ (first_mem x y z (lab i) g)
  by_cases hj : j=L.ord
  · simpa only [test,if_pos hj] using hb
  let w := moments t M.weights (L.A j)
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
    overflow x y z f s V p w (hw hj)
  have hq : (fun u => test L M j i (fun l => y (lab l) u)) =
      ∑ l, (w l * dd (t l) (t i) L.u) • y (lab l) := by
    funext u
    simp only [test,if_neg hj,Markers.read,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w]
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
#print axioms test_mem
end RectangularH3.Packet.Bin
