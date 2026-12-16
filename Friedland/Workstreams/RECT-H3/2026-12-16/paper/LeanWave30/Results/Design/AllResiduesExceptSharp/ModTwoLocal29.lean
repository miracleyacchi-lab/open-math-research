import ModTwoAssemble29
import HeteroReindex26

/-! Exact local rank for **every** q=3s+2 ≥ 5.  The combined rounding
uses one list of length 2+d+f, not three independently rounded lists. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

theorem account {K : Type} [Fintype K] {n : ℕ}
    (hk : 3*Fintype.card K = 3*(n+1)*(3*(n+1)-1)) (d f : ℕ) :
    3*(Fintype.card (External K n d f)+t n) + t n*L (t n+d) (t n+f) + (d+f+2) =
      3*((t n+d)*(t n+f)) + 3*((d+f+4)/3) := by
  have hL : L (t n+d) (t n+f)=6*n+8+d+f := by unfold L t; omega
  rw [show 3*(n+1)-1 = 3*n+2 by omega] at hk
  rw [hL]
  calc
    _ = 3*Fintype.card K + 3*(4+4*n+d*f+(d+f)*(2*(n+1)+1)+((d+f+4)/3)+t n)
      + t n*(6*n+8+d+f)+(d+f+2) := by
        simp only [External,Added,Links,Group,Fintype.card_sum,Fintype.card_prod,
          Fintype.card_fin,Fintype.card_bool,Fintype.card_unit]
        ring
    _ = _ := by rw [hk]; unfold t; ring

theorem actual_local {n a b r : ℕ} (ha : t n ≤ a) (hb : t n ≤ b)
    (hcost : 3*(a*b) ≤ 3*r+t n*L a b) (q : Fin (t n) ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q moment).map (MvPolynomial.eval p)).mulVec := by
  classical
  let d := a-t n
  let f := b-t n
  have hA : t n+d=a := Nat.add_sub_of_le ha
  have hB : t n+f=b := Nat.add_sub_of_le hb
  let A : GridAxis n d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simpa only [GridAxis,Fintype.card_sum,Fintype.card_fin] using hA)
  let B : GridAxis n f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simpa only [GridAxis,Fintype.card_sum,Fintype.card_fin] using hB)
  obtain ⟨K,fp,x,y,hk,prior⟩ := old_head (by omega : 0<n+1)
    (fun i => (Sum.inl (old n i) : GridAxis n d))
    (fun i => (Sum.inl (old n i) : GridAxis n f))
  let : Fintype K := fp
  have H := account hk d f
  rw [hA,hB] at H
  have hbound : Fintype.card (External K n d f) ≤ r-Fintype.card (Fin (t n)) := by
    rw [Fintype.card_fin]
    omega
  apply Hetero.reindex_local A B q moment
  apply Hetero.slice q moment Sum.inl Sum.inl (ModTwo.X x) (ModTwo.Y y) hbound
  intro S left right diag prod
  apply assemble x y S _ left right diag prod
  exact prior S (fun i j => left (old n i) j) (fun i j => right i (old n j))
    (fun i => diag (old n i)) (fun k => prod (.inl k))

#print axioms account
#print axioms actual_local
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
