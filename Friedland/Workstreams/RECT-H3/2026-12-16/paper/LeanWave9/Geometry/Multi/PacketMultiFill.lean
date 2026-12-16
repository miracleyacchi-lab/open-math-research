import PacketMultiProfile
import PacketStarFill

/-!
# Strided exterior completion

The interpolation prefix can be any explicit coordinate injection. Its
complement, not a presumed last interval, is completed by ordinary labels.
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin RectangularH3.Packet.Star

noncomputable section
variable {m n N k e b c h : ℕ}

theorem extend_cells {I : Type*} [Fintype I] {K : ℕ} (ι : Fin N ↪ Fin K)
    (A : Matrix I (Fin N) ℂ) (hi : Function.Injective A.mulVec)
    (S : Submodule ℂ (Fin K → ℂ)) (R : I → Fin K → ℂ) (hr : ∀ i, R i ∈ S)
    (he : ∀ i (q : Fin N), R i (ι q) = A i q)
    (hext : ∀ q : Fin K, q ∉ Set.range ι → axis q ∈ S) :
    S = ⊤ := by
  apply coefficient_cover S (Set.range ι)
  · intro v
    obtain ⟨u,hu⟩ := onto_dual A hi (fun q => v (ι q))
    refine ⟨∑ i, u i • R i,S.sum_mem fun i _ => S.smul_mem _ (hr i),?_⟩
    rintro _ ⟨q,rfl⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he]
    exact congrFun hu q
  exact hext

theorem fill_cells (P : Profile m n k e N)
    (E : Fin m ⊕ Fin k ≃ Fin b) (G : Fin h ⊕ Fin e ≃ Fin c)
    (S : Submodule ℂ (Flat b c))
    (hy : ∀ i w, pair (graph E P.Y i) w ∈ S)
    (hz : ∀ i v, pair v (axis (G (.inl i))) ∈ S)
    (V : Fin P.B → Fin m → Coords b) (Z : Fin m → Coords c)
    (hV : ∀ j i (p : Fin k), projection E P.Y (V j i) p =
      test P.L P.M j i (fun l => P.Y l p))
    (hZ : ∀ i (p : Fin e), Z i (G (.inr p)) = P.Z i p)
    (hr : ∀ j i, pair (V j i) (Z i) ∈ S)
    (hext : ∀ q : Fin (k*e), q ∉ Set.range P.idx →
      pair (tailLabel E (axis q.divNat)) (tailLabel G (axis q.modNat)) ∈ S)
    (v : Coords b) (w : Coords c) : pair v w ∈ S := by
  have hiff := quotient_row E G P.Y S hy hz
  apply (hiff v w).mpr
  have ht : S.comap (embed E G) = ⊤ := by
    refine extend_cells P.idx _ P.rank _ (fun r => slice E G P.Y (V r.1 r.2) (Z r.2))
      (fun r => (hiff _ _).mp (hr r.1 r.2)) ?_ ?_
    · intro r q
      rw [slice,hV,hZ]
      rfl
    intro q hq
    rw [← slice_axis E G P.Y]
    exact (hiff _ _).mp (hext q hq)
  rw [ht]
  exact Submodule.mem_top

end
#print axioms fill_cells
end RectangularH3.Packet.Multi
