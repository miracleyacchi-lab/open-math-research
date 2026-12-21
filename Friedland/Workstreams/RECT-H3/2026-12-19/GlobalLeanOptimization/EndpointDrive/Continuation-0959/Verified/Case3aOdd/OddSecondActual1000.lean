import OddSecondPaired1000
import Case3aTwoIntegerRight0941

/-! The strict odd second-normal layer away from the single small
arithmetic residue, obtained by actual disjoint pivot transfer. -/
namespace RectangularH3.Four
open Nodal Gale
noncomputable section

theorem odd_shared_large_grid_1000 {a b c m : ℕ} (h : Strict a b c) (ha : 5 ≤ a)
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
  have hmD : 4 ≤ m-1 := by omega
  have hLD : 2*(m-1) ≤ L a b := by omega
  have hRD : a*b = r+(L a b+2) := by omega
  have hDir (q : S ↪ Fin r) : ∃ U : Fin r → Fin a → ℂ, ∃ V : Fin r → Fin b → ℂ, Direct q U V :=
    AxisGraph.marked_direct_two h.first hb hRD hmD hLD (T := S) (by rw [hcS]; omega) q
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
  apply odd_grid_of_local h hE hab
  · intro t
    exact paired_from_double (by omega) hcS hq t
  · intro e
    have hcard : Fintype.card (Single m) ≤ (m-1)+1 := by
      change Fintype.card (Fin 1 ⊕ Fin (m-1)) ≤ _
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      omega
    obtain ⟨u,v,hD⟩ := AxisGraph.marked_direct_two h.first hb hRD hmD hLD hcard e
    refine ⟨u,v,?_⟩
    intro F hF hs
    apply hD F hF
    intro j i
    have hh := hs 0 j i
    have he (p : Single m) : singleCharge m 0 p = 1 := by
      rcases p with p|p
      · simp [singleCharge, Subsingleton.elim p (0 : Fin 1)]
      · rfl
    simpa only [he,one_mul] using hh


#print axioms odd_shared_large_grid_1000
end
end RectangularH3.Four

namespace RectangularH3.Backwards107

def sharedSpineCase3aTwoOddResidualHit1000 (a b c : ℕ) : Prop :=
  13 ≤ a ∧ deficit a b c=L a b+2 ∧ 2*deficit a b c≤3*b ∧
    ¬ sharedSpineCase3aTwoIntegerHit0941 a b c

theorem case3a_two_odd_residual_grid_1000 {a b c : ℕ}
    (hs : Strict a b c) (h : sharedSpineCase3aTwoOddResidualHit1000 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨ha,hf,hhh,hmiss⟩
  have hob := hs.ordered₁
  obtain ⟨hod,_⟩ := case3a_two_integer_miss_is_odd_right_0941 hs ha hf hhh hmiss
  let m := (a+b)/2
  have hsum : a+b=2*m+1 := by dsimp [m]; unfold L at hod; omega
  have hm : 9 ≤ m := by dsimp [m]; omega
  have hb : m+2≤b := by unfold L at hf; omega
  exact Four.odd_shared_large_grid_1000 hs (by omega) hf hsum hm hb

/-- The verified integer and odd-right constructions cover the entire
half-width second-normal stratum. -/
theorem case3a_two_full_grid_1000 {a b c : ℕ}
    (hs : Strict a b c) (ha : 13 ≤ a)
    (hf : deficit a b c=L a b+2) (hh : 2*deficit a b c≤3*b) :
    GridSpan a b c (expected a b c) := by
  classical
  by_cases hi : sharedSpineCase3aTwoIntegerHit0941 a b c
  · exact case3a_two_integer_grid_0941 hs hi
  · exact case3a_two_odd_residual_grid_1000 hs ⟨ha,hf,hh,hi⟩

#print axioms case3a_two_full_grid_1000

theorem case3a_two_odd_13_28_307_1000 : GridSpan 13 28 307 323 := by
  have hs : Strict 13 28 307 := ⟨by decide,by decide,by decide,by decide⟩
  have h : sharedSpineCase3aTwoOddResidualHit1000 13 28 307 := by
    unfold sharedSpineCase3aTwoOddResidualHit1000 sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hr : expected 13 28 307=323 := by decide +kernel
  simpa only [hr] using case3a_two_odd_residual_grid_1000 hs h

#print axioms case3a_two_odd_residual_grid_1000
#print axioms case3a_two_odd_13_28_307_1000
end RectangularH3.Backwards107
