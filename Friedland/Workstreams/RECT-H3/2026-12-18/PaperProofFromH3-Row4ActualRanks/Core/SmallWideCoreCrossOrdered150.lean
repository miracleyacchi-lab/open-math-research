import SmallWideCoreCrossRank150

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module
open scoped BigOperators
noncomputable section

/-- The actual ordered source and target have distinct labels even
though their block dimensions agree. -/
def firstCrossBlocks150 :
    Blocks149 (fun _ : Bool => 1) (fun _ => 3) (fun _ => 6) 9 where
  x l i := if l.1 then (Xsource150 l.2 i : ℂ) else (Xtarget150 l.2 i : ℂ)
  y g l _ := if g then (Ysource150 l : ℂ) else (Ytarget150 l : ℂ)
  F g i _ d := if g then (Fsource150 i d : ℂ) else (Ftarget150 i d : ℂ)

theorem firstCrossOrdered_zero150 (B : Fin 6 → Fin 3 → ℂ)
    (hB : OrderedCotangent149 firstCrossBlocks150 6 true false B) :
    B = 0 := by
  classical
  let w : Fin 18 → ℂ := fun t => B (coreColumn150.symm t).1 (coreColumn150.symm t).2
  have hw : (coreCrossCoeff150.map (Int.castRingHom ℂ)).mulVec w = 0 := by
    funext i
    change (∑ t : Fin 18, (coreCrossCoeff150 i t : ℂ) * w t) = 0
    rw [← Equiv.sum_comp coreColumn150,Fintype.sum_prod_type]
    simp only [w,Equiv.symm_apply_apply]
    unfold coreCrossCoeff150
    simp only [Equiv.symm_apply_apply]
    by_cases hi : i.val < 9
    · let d₀ : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      let a : Fin 9 := ⟨6+i.val/3,by omega⟩
      have hd (l : Fin 6) :
          (∑ d : Fin 3, (↑(if d.val=i.val%3 then Xsource150 l a * Ysource150 l else (0:ℤ)) : ℂ) * B l d) =
          ((Xsource150 l a:ℂ) * (Ysource150 l:ℂ)) * B l d₀ := by
        rw [Finset.sum_eq_single d₀]
        · simp [d₀]
        · intro d _ hn
          have hn' : d.val ≠ i.val%3 := fun he => hn (Fin.ext he)
          simp [hn']
        · simp
      simp only [dif_pos hi]
      change (∑ l : Fin 6, ∑ d : Fin 3,
        (↑(if d.val=i.val%3 then Xsource150 l a * Ysource150 l else (0:ℤ)) : ℂ) * B l d) = 0
      simp_rw [hd]
      simpa [firstCrossBlocks150] using hB.1 a (by change 6≤6+i.val/3; omega) (0 : Fin 1) d₀
    · simp only [dif_neg hi]
      by_cases hj : i.val < 15
      · let a : Fin 9 := ⟨i.val-9,by omega⟩
        simp only [dif_pos hj]
        change (∑ l : Fin 6, ∑ d : Fin 3, (↑((Xsource150 l a * Ysource150 l)*Ftarget150 a d) : ℂ)
          * B l d) = 0
        rw [Finset.sum_comm]
        have hh := hB.2.1 a (by change i.val-9<6; omega) (0 : Fin 1) (0 : Fin 1)
        simp only [firstCrossBlocks150,if_true,if_false,Bool.false_eq_true,Finset.sum_mul] at hh
        rw [← hh]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro l _
        push_cast
        ring
      · let l₀ : Fin 6 := ⟨i.val-15,by omega⟩
        simp only [dif_neg hj]
        rw [Finset.sum_eq_single l₀]
        · simpa [l₀,firstCrossBlocks150,mul_comm] using hB.2.2.1 l₀ (0 : Fin 1)
        · intro l _ hn
          have hn' : l.val ≠ i.val-15 := fun he => hn (Fin.ext he)
          simp [hn']
        · simp
  have he : w = 0 := coreCross_injective150 (by rw [hw,Matrix.mulVec_zero])
  funext l d
  have hh := congrFun he (coreColumn150 (l,d))
  simpa only [w,Equiv.symm_apply_apply,Pi.zero_apply] using hh

#print axioms firstCrossOrdered_zero150
end
end RectangularH3.FortyEight.SmallWide
