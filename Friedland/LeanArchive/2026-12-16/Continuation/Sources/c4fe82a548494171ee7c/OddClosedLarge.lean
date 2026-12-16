import PairedTransport
import OddSmallResidue

/-! The strict odd second-normal layer away from the single small
arithmetic residue, obtained by actual disjoint pivot transfer. -/
namespace RectangularH3.Four
open Nodal Gale
noncomputable section

theorem odd_shared_large_grid {a b c m : ℕ} (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b+2) (hab : a+b=2*m+1) (hm : 9 ≤ m)
    (hbwide : m+2 ≤ b) : GridSpan a b c (expected a b c) := by
  let r := expected a b c
  have hb := h.ordered₁
  have hL : L a b=2*m-1 := by unfold L; omega
  have hE' : deficit a b c=2*m+1 := by omega
  have hShape : a*b=r+2*m+1 := by unfold deficit at hE'; omega
  have hProd : (a-4)*(b-4)+4*(a+b)=a*b+16 := by
    have hA : a=(a-4)+4 := by omega
    have hB : b=(b-4)+4 := by omega
    conv_rhs => rw [hA,hB]
    rw [show a+b=(a-4)+(b-4)+8 by omega]
    ring
  have hR : 2*m+2 ≤ r := by omega
  obtain ⟨x,y,hxy,e,X,Y,hG⟩ := odd_overlap_large h ha hE hab hm hbwide
  let S := Stamps x y
  let s (i : Fin 2) (t : S) : Fin r := e (.inl (i,t))
  let p := e (.inr ())
  have hcS : Fintype.card S=m := (cardStamps x y).trans hxy
  have hW : Fintype.card (Fin a) * Fintype.card (Fin b) =
      Fintype.card (Fin r)+2*Fintype.card S+1 := by
    simpa only [Fintype.card_fin,hcS] using hShape
  have hLo : Fintype.card (Fin r)+(Fintype.card (Fin a)-1)+(Fintype.card (Fin b)-1)+2 ≤
      Fintype.card (Fin a) * Fintype.card (Fin b) := by
    simp only [Fintype.card_fin]
    omega
  have hDir (q : S ↪ Fin r) : ∃ U : Fin r → Fin a → ℂ, ∃ V : Fin r → Fin b → ℂ, Direct q U V :=
    odd_direct_large h ha hE hab (by omega) hcS.le q
  have htag : doubleTag s p = e := by
    funext q
    rcases q with ⟨i,t⟩|⟨⟩ <;> rfl
  have hwght : (doubleWeight : Fin 2 → Double S → ℂ) =
      (SwapChart.overlapCharge (x := x) (y := y)) := by
    funext i q
    rcases q with ⟨j,t⟩|⟨⟩ <;> rfl
  have hG' : GaleDirect (doubleTag s p) doubleWeight X Y := by rwa [htag,hwght]
  obtain ⟨z,hGz,hWz,hNz,hDz,hOz⟩ := generic_prepared
    (⟨0,by omega⟩ : Fin a) (⟨0,by omega⟩ : Fin b) s p
    (by omega) hW hLo hDir ⟨X,Y,hG'⟩
  have hRo : 2*Fintype.card S+2 ≤ Fintype.card (Fin r) := by simpa [hcS] using hR
  obtain ⟨q,hq⟩ := disjoint_choice hRo hGz hWz hNz hDz hOz
  apply odd_grid_of_pair h ha hE hab
  intro t
  exact paired_from_double (by omega) hcS hq t

theorem odd_second_grid_except_small {a b c m : ℕ} (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b+2) (hab : a+b=2*m+1)
    (hne : (a,b,c) ≠ (6,11,43)) : GridSpan a b c (expected a b c) := by
  by_cases hc : c ≤ (expected a b c-c)*(m-1)
  · exact odd_slack_grid h ha hE hab hc
  rcases broad_odd_switch_or_residue h ha hE hab (lt_of_not_ge hc) with ⟨hm,hb⟩|⟨rfl,rfl,rfl⟩
  · exact odd_shared_large_grid h ha hE hab hm hb
  · exact (hne rfl).elim

#print axioms odd_shared_large_grid
#print axioms odd_second_grid_except_small
end
end RectangularH3.Four
