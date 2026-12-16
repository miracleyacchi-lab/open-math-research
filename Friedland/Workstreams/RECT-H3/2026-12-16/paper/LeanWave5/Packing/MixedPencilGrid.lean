import MixedPencils
import PencilPlateau
import PlateauEndpoint
import Mathlib.Tactic.Linarith

/-! An unequal pencil decomposition. The geometry is blockwise; only the
number of marked rows must fit in every block. No uniform width or
divisibility of the excess is required. -/
namespace RectangularH3.Packing
open Nodal
open scoped Nat
noncomputable section

theorem mixed_count {n v num : ℕ} (q : Fin num → ℕ) :
    Fintype.card (MixedLabels n q (Fin ((n+2)*(v+2)))) +
        ((n+3)+(v+3)-1 + ∑ k, (q k+2)) =
      (n+3) * Fintype.card (MixedCols q (Fin (v+3))) := by
  simp only [MixedLabels, MixedCols, Aux, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_prod, Fintype.card_option]
  rw [show n+3+(v+3)-1 = n+v+5 by omega]
  rw [Nat.mul_add (n+3), Finset.mul_sum]
  have hcore : (n+2)*(v+2)+(n+v+5)=(n+3)*(v+3) := by ring
  have hsum : (∑ k : Fin num, ((q k+1)*(n+1)+q k)) + (∑ k, (q k+2)) =
      ∑ k, (n+3)*(q k+1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← hcore,← hsum]
  ac_rfl

theorem direct_mixed_pencils {a b r u w num : ℕ} (q : Fin num → ℕ)
    (ha : 4 ≤ a) (hu : 3 ≤ u) (hne : a ≠ u)
    (hwidth : w ≤ a+u-2) (hq : ∀ k, w ≤ q k+1)
    (hb : b = u + ∑ k, (q k+1))
    (hr : a*b = r + (a+u-1 + ∑ k, (q k+2))) :
    ∀ (T : Type) [Fintype T], Fintype.card T ≤ w+1 →
      ∀ s : T ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
        Direct s x y := by
  classical
  intro T _ hs s
  obtain ⟨n,hn⟩ : ∃ n, a=n+3 := ⟨a-3,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, u=v+3 := ⟨u-3,by omega⟩
  subst a u
  let R := Fin ((n+2)*(v+2))
  have hcap : Fintype.card T ≤ Fintype.card R := by
    simp only [R,Fintype.card_fin]
    have he : (n+2)*(v+2) = n*v+2*n+2*v+4 := by ring
    omega
  obtain ⟨t⟩ : Nonempty (T ↪ R) := Function.Embedding.nonempty_of_card_le hcap
  have hlim : Fintype.card T ≤ n+3+(v+3)-1 := by omega
  have hncore : ∃ x : R → Fin (n+3) → ℂ, ∃ y : R → Fin (v+3) → ℂ, Direct t x y := by
    simpa [R, show n+3-1=n+2 by omega, show v+3-1=v+2 by omega]
      using nodal_core ha hu hne t hlim
  obtain ⟨x,y,h⟩ := mixed_witness q t (fun k => by have := hq k; omega) hncore
  let J := MixedLabels n q R
  have hcB : Fintype.card (MixedCols q (Fin (v+3))) = b := by
    simpa [MixedCols,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] using hb.symm
  have hcR : Fintype.card J = r := by
    have he := mixed_count (n := n) (v := v) q
    rw [hcB,hr] at he
    exact Nat.add_right_cancel (show _ = _ from he)
  let f : Fin r ≃ J := Fintype.equivOfCardEq (by simpa using hcR.symm)
  let e : Fin b ≃ MixedCols q (Fin (v+3)) := Fintype.equivOfCardEq (by simpa using hcB.symm)
  exact direct_transport (s := ⟨fun p => Sum.inl (t p), fun _ _ hh => t.injective (Sum.inl.inj hh)⟩)
    (direct_relabel (Equiv.refl _) e h) f s le_rfl

/-- Put the entire width remainder in the first pencil. The proof does not
inspect the labels of the remaining blocks. -/
def wideQ (w extra n : ℕ) (k : Fin n) : ℕ := (w-1) + if k.val = 0 then extra else 0

theorem wideQ_sum {w extra n : ℕ} (hw : 0 < w) (hn : 0 < n) :
    ∑ k : Fin n, (wideQ w extra n k + 1) = n*w+extra := by
  let z : Fin n := ⟨0,hn⟩
  have hq (k : Fin n) : wideQ w extra n k+1 = w + if k=z then extra else 0 := by
    unfold wideQ
    have hz : (k.val=0) ↔ k=z := by
      change k.val=z.val ↔ k=z
      exact Fin.ext_iff.symm
    simp only [hz]
    split <;> omega
  simp only [hq,Finset.sum_add_distrib,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.card_univ,Nat.cast_id]

def MixedPencilGate (a b c : ℕ) : Prop :=
  let r := expected a b c
  let d := deficit a b c - L a b
  let w := c ⌈/⌉ (r-c)
  2 ≤ d ∧ c < r ∧
  ∃ u, 3 ≤ u ∧ u ≠ a ∧ w ≤ a+u-2 ∧ u+(d-1)*w ≤ b

theorem grid_of_mixed_pencil_gate {a b c : ℕ} (hs : Strict a b c)
    (hg : MixedPencilGate a b c) : GridSpan a b c (expected a b c) := by
  let r := expected a b c
  let d := deficit a b c-L a b
  let w := c ⌈/⌉ (r-c)
  change 2 ≤ d ∧ c < r ∧ ∃ u, 3 ≤ u ∧ u ≠ a ∧ w ≤ a+u-2 ∧ u+(d-1)*w ≤ b at hg
  obtain ⟨hd,hc,u,hu,hne,hwidth,hspace⟩ := hg
  have hcost : c ≤ (r-c)*w := (ceilDiv_le_iff_le_mul (by omega : 0 < r-c)).mp le_rfl
  have hw : 0 < w := by
    have := hs.ordered₂
    by_contra! hz
    rw [show w=0 by omega,mul_zero] at hcost
    omega
  let n := d-1
  let extra := b-(u+n*w)
  let q := wideQ w extra n
  have hsum : ∑ k : Fin n, (q k+1) = n*w+extra := wideQ_sum hw (by dsimp [n]; omega)
  have hlength : b = u + ∑ k : Fin n, (q k+1) := by
    rw [hsum]
    change u+n*w ≤ b at hspace
    dsimp only [extra]
    omega
  have hE : deficit a b c = a+u-1 + ∑ k : Fin n, (q k+2) := by
    have hsum' : ∑ k : Fin n, (q k+2) = (∑ k : Fin n, (q k+1))+n := by
      simp [show ∀ k : Fin n, q k+2 = (q k+1)+1 from fun _ => rfl, Finset.sum_add_distrib]
    rw [hsum']
    have ha := hs.first
    dsimp only [d,n,L] at *
    omega
  have hprod : a*b = r+(a+u-1 + ∑ k : Fin n, (q k+2)) := by
    obtain ⟨_,hh⟩ := expected_pos_lt_product hs
    change r < a*b at hh
    change a*b-r = _ at hE
    omega
  apply grid_of_complex
  apply span_of_direct (d := r-c) (w := w) (Nat.add_sub_of_le hc.le) hcost
  apply direct_mixed_pencils q hs.first hu (Ne.symm hne) hwidth _ hlength hprod
  intro k
  unfold q wideQ
  split <;> omega

end
#print axioms mixed_count
#print axioms grid_of_mixed_pencil_gate
end RectangularH3.Packing
