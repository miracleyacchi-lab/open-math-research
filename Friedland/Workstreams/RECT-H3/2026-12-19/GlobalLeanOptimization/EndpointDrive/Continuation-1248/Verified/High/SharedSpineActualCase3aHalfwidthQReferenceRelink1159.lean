import SharedSpineHalfKLabelRoster
import SharedSpineActualFixedPShiftCountedRelink1159

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

set_option maxHeartbeats 1100000 in
theorem actual_case3a_halfwidth_raw_schubert_reference
    [IsAlgClosed ℂ] {a b c : ℕ} (_hs : Strict a b c)
    (ha : 7 ≤ a) (hF : L a b + 10 ≤ deficit a b c)
    (hHalf : 2*(deficit a b c-b) ≤ b) :
    let n := a-2
    let f := deficit a b c - L a b
    let d := f+n
    let k := halfK b d n f
    let b₀ := b-k
    ∀ Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ Fin d) × Fin f) ℂ,
    Q ≠ 0 →
    ∃ (x : Fin (expected a b c) → Fin a → ℂ) (y : Fin (expected a b c) → Fin b → ℂ)
      (mark : Fin k ↪ Fin (expected a b c))
      (C : Matrix (ReserveY b₀ k ⊕ Fin d) (Fin a × Fin b) ℂ)
      (Frame : Fin k → Matrix (Fin a × Fin b) (Fin f) ℂ),
      (∀ i, Function.Injective (Frame i).mulVec) ∧
      (∀ i, LinearMap.range (Frame i).mulVecLin =
        LinearMap.ker (rawPairNormalConstraint x y (mark i)).mulVecLin) ∧
      eval (fun t => (C * Frame t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  dsimp only
  intro Q hQ
  let n := a-2
  let f := deficit a b c-L a b
  let d := f+n
  let k := halfK b d n f
  let b₀ := b-k
  let D := Fin d
  let G := Fin (n-1)
  let I := Bool ⊕ (G ⊕ Empty)
  have hL : L a b = b+n := by unfold L n; omega
  have hD : d = deficit a b c-b := by dsimp only [d,f]; omega
  have hn : 2 ≤ n := by omega
  have hHB : 2*d ≤ b := by rwa [hD]
  have hfd : f ≤ d := Nat.le_add_right _ _
  obtain ⟨batch,hk,hW⟩ := halfK_label_roster (b := b) (f := f) (n := n) hn hHB
  change k ≤ b at hk
  have hres (j : Fin k) : k + Fintype.card {i : Fin k // batch i = batch j}*f ≤ b₀+k := by
    have h := (hW (batch j)).2.2
    change d+f*Fintype.card {i : Fin k // batch i = batch j} ≤ b₀ at h
    have h' : f*Fintype.card {i : Fin k // batch i = batch j} ≤ b₀ := by omega
    rw [Nat.mul_comm _ f,add_comm k]
    exact Nat.add_le_add_right h' k
  let t₀ := Fintype.card {i : Fin k // batch i = none}
  have ht₀ : 0 < t₀ := (hW none).1
  have hFirst : Fintype.card D * t₀ ≤ b₀ := by
    simpa only [D,Fintype.card_fin] using (hW none).2.1
  let _ : Nonempty D := ⟨⟨0,by omega⟩⟩
  obtain ⟨len,hlen,⟨e⟩⟩ := fixedP_literal_lengths_and_core (K := ℂ) (D := D) b₀ t₀ ht₀ hFirst
  have hsCard : Fintype.card (FirstAffineRows batch none d) ≤ Fintype.card (Fin b₀) := by
    simp only [FirstAffineRows,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm]
    exact (hW none).2.1
  obtain ⟨sel⟩ := Function.Embedding.nonempty_of_card_le hsCard
  have hcI : Fintype.card I = n+1 := by simp [I,G]; omega
  have ha' : Fintype.card (Option I) = Fintype.card (Fin a) := by
    simp only [Fintype.card_option,Fintype.card_fin,hcI]
    omega
  let eA := LinearEquiv.piCongrLeft' ℂ (fun _ : Option I => ℂ) (Fintype.equivOfCardEq ha')
  have hb' : Fintype.card (Fin b₀ ⊕ Fin k) = Fintype.card (Fin b) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  let eB := (LinearEquiv.sumArrowLequivProdArrow (Fin b₀) (Fin k) ℂ ℂ).symm.trans
    (LinearEquiv.piCongrLeft' ℂ (fun _ : Fin b₀ ⊕ Fin k => ℂ) (Fintype.equivOfCardEq hb'))
  have hSplit (l : I) : Fintype.card {j // j ≠ l} = d-f := by
    rw [Fintype.card_subtype_compl (fun j => j=l),Fintype.card_subtype_eq,hcI]
    omega
  have rLe : expected a b c ≤ a*b := by
    have hp : 0 < L a b + c := by omega
    have heq : expected a b c = (a*b*c ⌈/⌉ (L a b + c)) := by
      unfold expected
      congr 1
      change a+b+c-2 = a+b-2+c
      omega
    rw [heq,_root_.ceilDiv_le_iff_le_mul hp,Nat.mul_comm (L a b + c)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hRank : expected a b c + (b+d) = a*b := by
    have he : deficit a b c = a*b - expected a b c := rfl
    omega
  have hG : Nonempty G := ⟨⟨0,by omega⟩⟩
  let _ : Nonempty G := hG
  exact actual_fixedP_Q_raw_from_original_shift_counted (D := D) (G := G) (Z := Empty)
    hfd batch (Fintype.card_fin d) hres (fun _ g _ => by simpa only [Nat.mul_comm f] using (hW g).2.2)
    (fun g => Fintype.card_pos_iff.mp (hW (.some g)).1) (fun g => (hW (.some g)).2.1)
    sel len e hlen eA eB hSplit hRank Q hQ

#print axioms actual_case3a_halfwidth_raw_schubert_reference
end RectangularH3.SharedSpine.Literal
