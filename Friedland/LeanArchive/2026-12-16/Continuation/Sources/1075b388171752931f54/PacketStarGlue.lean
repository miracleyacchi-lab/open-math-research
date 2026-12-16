import PacketStarSpecialize
import PacketStarAlign
import PacketStarActual

/-!
# Simultaneous star gluing

The intersection is over raw labels only. The source slopes, derivative
exponent, first directions and second directions are the same in every
test. All rows go through one common two-stage space before its lift.
-/
namespace RectangularH3.Packet.Star
open Matrix

noncomputable section
variable {m r n a b c k e N : ℕ} {t : Fin m → ℂ}
variable (L : Bin.Layout m n)

def place (g : Coords a) : Flat b c →ₗ[ℂ] Ambient a b c where
  toFun w p := g p.1 * w p.2
  map_add' v w := by funext p; simp only [Pi.add_apply,mul_add]
  map_smul' d v := by
    funext p; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ac_rfl

variable (x f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a)
    (y : ListOf r b) (z : ListOf r c) (G : Groups m r) (g : Coords a)

theorem realize (h : Aligned G t L.u x f s V g) (ht : Function.Injective t)
    (hg : Function.Injective G.triple) (hb : b≤m+m) (hy : Spark (Matrix.of y))
    (hr : Ready G t L.u n y z) (v : Coords b) (w : Coords c) :
    box g v w ∈ transfer x y z f s V := by
  obtain ⟨W,hW,hA⟩ := hr
  have hrow (j : Key m r n b c) :
      place g (rows G t L.u W y z j) ∈ transfer x y z f s V := by
    rcases j with i|⟨i,l⟩|⟨i,l⟩|⟨j,i⟩
    · exact base_transfer y z (first_mem x y z i g)
    · change box g (y (G.part i)) (axis l) ∈ _
      rw [← h.part i]
      exact base_transfer y z (last_mem x y z (G.part i) _)
    · exact h.middle y z ht hg hb hy i (axis l)
    exact signal_mem L x y z f s V G g ht h.slope h.motion i (fun l => h.src l i)
      (fun l => (h.link i l).symm.trans (h.link i i)) (fun l => h.link l i) W hW j
  obtain ⟨d,hd⟩ := hA (pair v w)
  have he : ∑ j, d j • rows G t L.u W y z j = pair v w := by
    funext p
    have h' := congrFun hd p
    rw [Matrix.mulVec_apply_eq_sum] at h'
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← h',starMat,Matrix.of_apply,mul_comm]
  change place g (pair v w) ∈ _
  rw [← he,map_sum]
  simp_rw [map_smul]
  exact (transfer x y z f s V).sum_mem fun i _ => (transfer x y z f s V).smul_mem _ (hrow i)

theorem glue (groups : Fin a → Groups m r)
    (h : ∀ g, Aligned (groups g) t L.u x f s V (axis g))
    (ht : Function.Injective t) (hg : ∀ g, Function.Injective (groups g).triple)
    (hb : b≤m+m)
    (A : ∀ g, Chart (fun w : Raw r b c → ℂ =>
      Ready (groups g) t L.u n (rawY w) (rawZ w))) : GridSpan a b c r := by
  obtain ⟨w,hy,hw⟩ := ((raw_spark r b c).pair (Chart.all A)).ex
  have htop : transfer x (rawY w) (rawZ w) f s V = ⊤ :=
    all_boxes _ fun g => realize L x f s V _ _ (groups g) _ (h g) ht (hg g) hb hy (hw g)
  obtain ⟨θ,_,hθ⟩ := exists_top htop
  obtain ⟨δ,_,hδ⟩ := exists_top hθ
  exact grid_of_complex (complex_of_top _ _ _ hδ)

end
#print axioms glue
end RectangularH3.Packet.Star
