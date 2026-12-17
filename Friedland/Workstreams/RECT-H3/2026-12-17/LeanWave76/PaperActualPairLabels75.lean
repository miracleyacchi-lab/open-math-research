import PaperAllPairsOpen75
import Mathlib.Data.Fintype.EquivFin
open scoped BigOperators
namespace RectangularH3.Paper
section

theorem pair_label_capacity75 {a b r E : ℕ}
    (ha : 4≤a) (hb : 2≤b) (hE : E≤2*b) (hr : r+E=a*b) :
    2+(a-2)*(b-2)≤r := by
  have hMul : a*b=(a-2)*(b-2)+2*(a-2)+2*(b-2)+4 := by
    calc
      _ = (a-2+2)*(b-2+2) := by rw [Nat.sub_add_cancel (by omega : 2≤a),Nat.sub_add_cancel hb]
      _ = _ := by ring
  omega

private theorem fin_two_cases75 (i : Fin 2) : i=0 ∨ i=1 := by
  have hi := i.isLt
  by_cases h : i.val=0
  · left; exact Fin.ext h
  · right; apply Fin.ext; change i.val=1; omega

theorem pair_label_embedding75 {a b r : ℕ} (h : 2+(a-2)*(b-2)≤r) (p q : Fin r) (hn : p≠q) :
    ∃ e : MarkedTag75 a b ↪ Fin r,
      ∀ i : Fin 2, e (Sum.inl i) = if i=0 then p else q := by
  classical
  let B := (Finset.univ.erase p).erase q
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨Ne.symm hn,Finset.mem_univ _⟩
  have hcard : B.card = r-2 := by
    change ((Finset.univ.erase p).erase q).card = _
    rw [Finset.card_erase_of_mem hq,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ,Fintype.card_fin]
    omega
  have hc : Fintype.card (Fin (a-2) × Fin (b-2))≤B.card := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hcard]
    omega
  obtain ⟨T,hT⟩ := Function.Embedding.exists_of_card_le_finset hc
  have hd (g : Fin (a-2) × Fin (b-2)) : T g ≠ p ∧ T g ≠ q := by
    have he : T g ∈ B := hT ⟨g,rfl⟩
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1, (Finset.mem_erase.mp he).1⟩
  let f : MarkedTag75 a b → Fin r := Sum.elim (fun i => if i=0 then p else q) T
  have hf : Function.Injective f := by
    intro x y hxy
    rcases x with i|g <;> rcases y with j|k
    · change (if i=0 then p else q)=(if j=0 then p else q) at hxy
      rcases fin_two_cases75 i with rfl|rfl <;> rcases fin_two_cases75 j with rfl|rfl <;>
        simp_all
    · change (if i=0 then p else q)=T k at hxy
      by_cases hi : i=0
      · rw [if_pos hi] at hxy
        exact ((hd k).1 hxy.symm).elim
      · rw [if_neg hi] at hxy
        exact ((hd k).2 hxy.symm).elim
    · change T g=(if j=0 then p else q) at hxy
      by_cases hj : j=0
      · rw [if_pos hj] at hxy
        exact ((hd g).1 hxy).elim
      · rw [if_neg hj] at hxy
        exact ((hd g).2 hxy).elim
    · exact congrArg Sum.inr (T.injective hxy)
  exact ⟨⟨f,hf⟩,fun _ => rfl⟩
end
#print axioms pair_label_capacity75
#print axioms pair_label_embedding75
end RectangularH3.Paper
