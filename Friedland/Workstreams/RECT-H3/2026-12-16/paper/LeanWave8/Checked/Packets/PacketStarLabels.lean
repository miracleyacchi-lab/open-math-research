import PacketStarChart
import PacketCover

/-!
# A raw label assignment with no reuse of exterior donors
-/
namespace RectangularH3.Packet.Star
open Matrix Bin

noncomputable section
variable {m r n b c k e N : ℕ}

def Groups.triple (G : Groups m r) : Two m ⊕ Fin m → Fin r :=
  Sum.elim (Sum.elim G.part G.full) G.src


theorem labels (G : Groups m r) (hg : Function.Injective G.triple)
    (E : Fin m ⊕ Fin k ≃ Fin b) (C : Fin (m+m) ⊕ Fin e ≃ Fin c)
    (Y H : Fin m → Coords k) (z₀ : Fin m → ℂ)
    (hr : m+m+m+(k*e-N) ≤ r) :
    ∃ (y : ListOf r b) (z : ListOf r c),
      (∀ i, y (G.src i) = donor E i) ∧
      (∀ i, y (G.part i) = graph E Y i) ∧
      (∀ i, y (G.full i) = graph E H i) ∧
      (∀ i (j : Fin e), z (G.src i) (C (.inr j)) = (z₀ i)^j.val) ∧
      (∀ i : Two m, z (Sum.elim G.part G.full i) = axis (C (.inl (finSumFinEquiv i)))) ∧
      ∀ q : Fin (k*e), N ≤ q.val → ∃ l,
        y l = tailLabel E (axis q.divNat) ∧ z l = tailLabel C (axis q.modNat) := by
  have hc : Fintype.card (Two m ⊕ Fin m)+Fintype.card (Fin (k*e-N))≤r := by
    simpa only [Two,Fintype.card_sum,Fintype.card_fin] using hr
  obtain ⟨f,hf,hx⟩ := fresh_labels G.triple hc
  let ι := Sum.elim G.triple f
  have hi : Function.Injective ι := hg.sumElim hf hx
  let y₀ : Two m ⊕ Fin m → Coords b :=
    Sum.elim (Sum.elim (graph E Y) (graph E H)) (donor E)
  let Z (i : Fin m) (j : Fin e) := (z₀ i)^j.val
  let z₁ : Two m ⊕ Fin m → Coords c := Sum.elim
    (fun i => axis (C (.inl (finSumFinEquiv i)))) (fun i => tailLabel C (Z i))
  let index (p : Fin (k*e-N)) : Fin (k*e) := ⟨N+p.val,by omega⟩
  let a := Sum.elim y₀ (fun p => tailLabel E (axis (index p).divNat))
  let d := Sum.elim z₁ (fun p => tailLabel C (axis (index p).modNat))
  let y := Function.extend ι a 0
  let z := Function.extend ι d 0
  refine ⟨y,z,fun i => hi.extend_apply a 0 (.inl (.inr i)),
    fun i => hi.extend_apply a 0 (.inl (.inl (.inl i))),
    fun i => hi.extend_apply a 0 (.inl (.inl (.inr i))),?_,
    fun i => hi.extend_apply d 0 (.inl (.inl i)),?_⟩
  · intro i j
    have he : z (G.src i) = tailLabel C (Z i) := hi.extend_apply d 0 (.inl (.inr i))
    rw [he]
    simp [tailLabel,Z]
  intro q hq
  let p : Fin (k*e-N) := ⟨q.val-N,by omega⟩
  have eq : index p = q := Fin.ext (Nat.add_sub_of_le hq)
  refine ⟨f p,?_⟩
  rw [← eq]
  exact ⟨hi.extend_apply a 0 (.inr p),hi.extend_apply d 0 (.inr p)⟩

end
#print axioms labels
end RectangularH3.Packet.Star
