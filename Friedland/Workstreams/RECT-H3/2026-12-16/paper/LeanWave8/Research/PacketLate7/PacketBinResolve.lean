import PacketBinTangent
import PacketBinFull

/-!
# Simultaneous cancellation at every full receiver

Use a single stack U with a common column of ones. The full recipients
need not have independent velocities: the sum of their directional
components suffices. Each recipient reads its own block of U via H.
-/
namespace RectangularH3.Packet.Bin
open Matrix

noncomputable section
variable {m n a b c r k : ℕ} {D J : Type*} [Fintype D]
variable {t : Fin m → ℂ} (L : Layout m n) (M : Markers t)
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a) (lab : Fin m → Fin r) (g : Coords a)

theorem stack_pivot (i : Fin m) (w : Fin m → ℂ) (U : Matrix (Fin m) J ℂ)
    (hw : vecMul w U = 0) (v : D → Coords a)
    (P : D → Coords b →ₗ[ℂ] Coords k) (H : D → (J → ℂ) →ₗ[ℂ] Coords k)
    (hf : f (lab i) = ∑ d, v d)
    (hk : ∀ d, LinearMap.ker (P d) ≤ ownerSpan x y (v d))
    (hy : ∀ d l, P d (y (lab l)) = H d (U l)) :
    (∑ l, w l • pivot y z f (lab i) (lab l)) ∈ tangentRows x y z := by
  have hz : ∑ l, w l • U l = 0 := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact congrFun hw j
  have hm (d : D) : ∑ l, w l • y (lab l) ∈ ownerSpan x y (v d) := by
    apply hk d
    rw [LinearMap.mem_ker,map_sum]
    simp_rw [map_smul,hy]
    have hx := congrArg (H d) hz
    simp only [map_sum,map_smul,map_zero] at hx
    exact hx
  have hb : ∑ d, middleBox (v d) (z (lab i)) (∑ l, w l • y (lab l)) ∈ tangentRows x y z :=
    (tangentRows x y z).sum_mem fun d _ => owner_rows x y z (v d) (z (lab i)) (hm d)
  have he (Y : Coords b) :
      middleBox (f (lab i)) (z (lab i)) Y = ∑ d, middleBox (v d) (z (lab i)) Y := by
    change box _ _ _ = ∑ d, box (v d) Y _
    rw [hf]
    funext p
    simp only [box,Finset.sum_apply,Finset.sum_mul]
  rw [← he,map_sum] at hb
  simp_rw [map_smul] at hb
  exact hb

theorem stack_mem (ht : Function.Injective t)
    (hs : ∀ l, s (lab l) = t l) (hv : ∀ l, V (lab l) = t l ^ L.u • g)
    (ho : ∀ l i, x (lab l) = x (lab i))
    (U : Matrix (Fin m) J ℂ) (wu : ∀ j, j ≠ L.ord →
      vecMul (moments t M.weights (L.A j)) U = 0) (v : D → Coords a)
    (P : D → Coords b →ₗ[ℂ] Coords k) (H : D → (J → ℂ) →ₗ[ℂ] Coords k)
    (hf : ∀ l, f (lab l) = ∑ d, v d)
    (hk : ∀ d, LinearMap.ker (P d) ≤ ownerSpan x y (v d))
    (hy : ∀ d l, P d (y (lab l)) = H d (U l)) (j : Fin n) (i : Fin m) :
    box g (fun p => test L M j i (fun l => y (lab l) p)) (z (lab i)) ∈
      transfer x y z f s V :=
  test_mem L M x y z f s V lab g ht hs hv i (fun l => ho l i)
    (fun l => (hf l).trans (hf i).symm) j fun hj =>
    stack_pivot x y z f lab i _ U (wu j hj) v P H (hf i) hk hy

end
#print axioms stack_mem
end RectangularH3.Packet.Bin
