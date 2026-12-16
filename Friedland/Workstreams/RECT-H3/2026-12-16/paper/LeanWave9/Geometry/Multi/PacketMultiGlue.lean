import PacketMultiOutput
import PacketStarGlue

/-!
# Every target chart is realized in a common limit of actual tangent rows
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin RectangularH3.Packet.Star

noncomputable section
variable {m d r n a b c : ℕ} {t : Fin m → ℂ}
variable (L : Bin.Layout m n) (G : Fin a → Family m d r) (δ : Fin a → Fin d → Coords a)
    (x f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a)

def Covers : Prop := ∀ (g : Fin a) (j : Fin d), ∃ h l,
    (G g).full j = (G h).src ∧ δ h l = axis g

theorem realize_target (ht : Function.Injective t)
    (h : ∀ g, Source (G g) t L.u x f s V (δ g) (axis g))
    (hc : Covers G δ) (y : ListOf r b) (z : ListOf r c)
    (hop : ∀ g, Open (G g) t L.u n y z) (g : Fin a)
    (v : Coords b) (w : Coords c) :
    box (axis g) v w ∈ transfer x y z f s V := by
  obtain ⟨_,W,hW,hA⟩ := hop g
  have hrow (j : Token m d r n b c) :
      place (axis g) (available (G g) t L.u W y z j) ∈ transfer x y z f s V := by
    rcases j with i|⟨i,l⟩|⟨i,l⟩|⟨j,i⟩
    · exact base_transfer y z (first_mem x y z i (axis g))
    · change box (axis g) (y ((G g).part i)) (axis l) ∈ _
      rw [← (h g).part i]
      exact base_transfer y z (last_mem x y z ((G g).part i) _)
    · cases i with
      | inl i =>
        change box (axis g) (axis l) (z ((G g).part i)) ∈ _
        rw [← (h g).part i]
        exact base_transfer y z (middle_mem x y z ((G g).part i) _)
      | inr ji =>
        obtain ⟨j,i⟩ := ji
        obtain ⟨g',l',hg',hl'⟩ := hc g j
        change box (axis g) (axis l) (z ((G g).full j i)) ∈ _
        rw [hg',← hl']
        exact (h g').isolate y z ht i ((hop g').1 i) l' _
    exact (h g).output_mem L y z ht i W (hW i) j
  obtain ⟨q,hq⟩ := hA (pair v w)
  have he : ∑ j, q j • available (G g) t L.u W y z j = pair v w := by
    funext p
    have h' := congrFun hq p
    rw [Matrix.mulVec_apply_eq_sum] at h'
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← h',rawMat,Matrix.of_apply,mul_comm]
  change place (axis g) (pair v w) ∈ _
  rw [← he,map_sum]
  simp_rw [map_smul]
  exact (transfer x y z f s V).sum_mem fun i _ => (transfer x y z f s V).smul_mem _ (hrow i)

theorem global_glue (ht : Function.Injective t)
    (h : ∀ g, Source (G g) t L.u x f s V (δ g) (axis g))
    (hc : Covers G δ)
    (hop : ∀ g, Chart (fun w : Raw r b c → ℂ =>
      Open (G g) t L.u n (rawY w) (rawZ w))) : GridSpan a b c r := by
  obtain ⟨w,hw⟩ := (Chart.all hop).ex
  have htop : transfer x (rawY w) (rawZ w) f s V = ⊤ :=
    all_boxes _ (realize_target L G δ x f s V ht h hc _ _ hw)
  obtain ⟨θ,_,hθ⟩ := exists_top htop
  obtain ⟨ε,_,hε⟩ := exists_top hθ
  exact grid_of_complex (complex_of_top _ _ _ hε)

end
#print axioms global_glue
end RectangularH3.Packet.Multi
