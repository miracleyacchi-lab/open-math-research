import PacketOverflowActual
import PacketOverflowOutput
import PacketOverflowChart

/-! Local end-to-end recipe: an overflow coefficient chart becomes actual
ambient transfer rows for a simultaneous receiver test. All coefficient
choices use the same square-block lift. -/
namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {W : Type*} {a b c r n m d k l f : ℕ}

theorem realized_demands
    (x f₀ V : ListOf r a) (y : ListOf r b) (z : ListOf r c) (s : Fin r → ℂ)
    (ext : Fin n → Fin r) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a) (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f₀ (inc i)=g) (hs : Function.Injective (s ∘ inc))
    (ho : ∀ j, x (own j)=g) (P : Coords b →ₗ[ℂ] Coords k)
    (hP : ∀ Y, P Y=0 → ∃ v : Coords d, Y=∑ j, v j • y (own j))
    (Y : Fin k → Coords b) (Z : Fin l → Coords c)
    (hzY : ∀ w : Coords k, P (∑ j, w j • Y j)=w)
    (oy oz : Fin n → Coords d) (raw : Raw n k l m → ℂ)
    (hy : ∀ t, y (ext t) = (∑ j, raw (t,.inl j) • Y j) + ∑ j, oy t j • y (own j))
    (hz : ∀ t, z (ext t) = (∑ j, raw (t,.inr (.inl j)) • Z j) +
      (∑ j, oz t j • z (own j)) + ∑ j, raw (t,.inr (.inr j)) • z (inc j))
    (F : Matrix (Fin k) (Fin m) (MvPolynomial W ℂ))
    (B : Fin m → Matrix (Fin f) (Fin m) (MvPolynomial W ℂ))
    (e : Fin k ↪ Fin m) (p : W → ℂ)
    (hdet : eval p (squarePart F e).det ≠ 0)
    (hF : ∀ w : Coords m, (F.map (eval p)).mulVec w=P (∑ j, w j • y (inc j)))
    (R : Ambient a b c →ₗ[ℂ] Coords f)
    (hB : ∀ w : Fin m × Fin m → ℂ,
      R (driftMap x y z f₀ s V (incoming_plan inc g hx hf hs) w) =
      ∑ i, ((B i).map (eval p)).mulVec (fun j => w (i,j)))
    (hRank : Function.Surjective
      ((tests (fun i j v => eval p (outputNumerator F B e i j v) /
          eval p (squarePart F e).det)).map (eval raw)).mulVec) :
    ∀ t : Coords f, ∃ v ∈ transfer x y z f₀ s V, R v = t := by
  intro t
  obtain ⟨q,hq,hout⟩ := extra_from_dependencies _ raw hRank t
  let u (t : Fin n) (i : Fin k) := raw (t,.inl i)
  let v (t : Fin n) (i : Fin l) := raw (t,.inr (.inl i))
  let iz (t : Fin n) (i : Fin m) := raw (t,.inr (.inr i))
  let w (ij : Fin m × Fin m) := lifted F e p (needs u iz q ij.1) ij.2
  have hproj (i : Fin m) : P (∑ j, w (i,j) • y (inc j)) =
      P (∑ t, (q t * iz t i) • ∑ j, u t j • Y j) := by
    rw [← hF, show (fun j => w (i,j)) = lifted F e p (needs u iz q i) from rfl,
      selected_section F e p hdet]
    rw [map_sum]
    simp_rw [map_smul, hzY]
    funext j
    simp only [needs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hact := specified_actual x f₀ V y z s ext inc own g hx hf hs ho P hP Y Z u v
    oy oz iz hy hz q hq w hproj
  refine ⟨_,hact,?_⟩
  rw [hB]
  funext i
  simp only [Finset.sum_apply, w]
  rw [output_with_needs]
  exact hout i

#print axioms realized_demands
end
end RectangularH3.Packet.Overflow
