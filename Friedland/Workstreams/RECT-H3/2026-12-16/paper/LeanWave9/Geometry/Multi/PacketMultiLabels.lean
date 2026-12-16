import PacketMultiChart
import PacketMultiFill
import PacketCover

/-!
# Installing one profile on disjoint raw labels

Full and partial owners and the source are all distinct. Fresh exterior
labels are reserved exactly for the missing coordinate pairs, including
any gaps from the strided profile.
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin RectangularH3.Packet.Star

noncomputable section
variable {m d r n b c k e N : ℕ}

def headEquiv (m d : ℕ) : Head m d ≃ Fin (m+d*m) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem get_labels (G : Family m d r) (hg : Function.Injective G.all)
    (E : Fin m ⊕ Fin k ≃ Fin b) (C : Fin (m+d*m) ⊕ Fin e ≃ Fin c)
    (P : Profile m n k e N) (H : Fin d → Fin m → Coords k)
    (hr : m+d*m+m+(k*e-N) ≤ r) :
    ∃ (y : ListOf r b) (z : ListOf r c),
      (∀ i, y (G.src i) = donor E i) ∧
      (∀ i, y (G.part i) = graph E P.Y i) ∧
      (∀ j i, y (G.full j i) = graph E (H j) i) ∧
      (∀ i (j : Fin e), z (G.src i) (C (.inr j)) = P.Z i j) ∧
      (∀ i : Head m d, z (G.head i) = axis (C (.inl (headEquiv m d i)))) ∧
      ∀ q : Fin (k*e), q ∉ Set.range P.idx → ∃ l,
        y l = tailLabel E (axis q.divNat) ∧ z l = tailLabel C (axis q.modNat) := by
  classical
  let T := {q : Fin (k*e) // q ∉ Set.range P.idx}
  have hc : Fintype.card (Head m d ⊕ Fin m)+Fintype.card T≤r := by
    unfold T
    rw [Fintype.card_subtype_compl (fun p => p ∈ Set.range P.idx),
      Fintype.card_fin,← Fintype.card_congr (Equiv.ofInjective _ P.idx.injective)]
    simpa only [Head,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hr
  obtain ⟨f,hf,hx⟩ := fresh_labels G.all hc
  let ι := Sum.elim G.all f
  have hi : Function.Injective ι := hg.sumElim hf hx
  let y₀ : Head m d ⊕ Fin m → Coords b :=
    Sum.elim (Sum.elim (graph E P.Y) (fun p => graph E (H p.1) p.2)) (donor E)
  let z₁ : Head m d ⊕ Fin m → Coords c := Sum.elim
    (fun i => axis (C (.inl (headEquiv m d i)))) (fun i => tailLabel C (P.Z i))
  let a := Sum.elim y₀ (fun p : T => tailLabel E (axis p.val.divNat))
  let s := Sum.elim z₁ (fun p : T => tailLabel C (axis p.val.modNat))
  let y := Function.extend ι a 0
  let z := Function.extend ι s 0
  refine ⟨y,z,fun i => hi.extend_apply a 0 (.inl (.inr i)),
    fun i => hi.extend_apply a 0 (.inl (.inl (.inl i))),
    fun j i => hi.extend_apply a 0 (.inl (.inl (.inr (j,i)))),?_,
    fun i => hi.extend_apply s 0 (.inl (.inl i)),?_⟩
  · intro i j
    have he : z (G.src i) = tailLabel C (P.Z i) := hi.extend_apply s 0 (.inl (.inr i))
    rw [he]
    simp [tailLabel]
  intro q hq
  let p : T := ⟨q,hq⟩
  exact ⟨f p,hi.extend_apply a 0 (.inr p),hi.extend_apply s 0 (.inr p)⟩

end
#print axioms get_labels
end RectangularH3.Packet.Multi
