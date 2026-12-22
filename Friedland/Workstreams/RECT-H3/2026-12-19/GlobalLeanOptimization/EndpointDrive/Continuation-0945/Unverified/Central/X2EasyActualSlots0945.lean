import X2EasyQuotientRank0945

namespace RectangularH3.X2
open Module

variable {k V I F H : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [Fintype I] [Fintype F]

/-- Eq. (69) restricted to actual original basic labels F. The diagonal
uses the free convention in the proof of §8.38. With v=s, every quotient
on distinct labels equals one, including labels not in the chosen bank. -/
noncomputable def easyOriginalDivided0945
    (Y : F → V) (s : F → k) (a : H → F) (h : H) (w : F → k) : V := by
  classical
  exact ∑ j : F, (w j * if j = a h then 1 else (s j - s (a h)) / (s j - s (a h))) • Y j

open scoped Classical in
theorem easy_actual_slots_onto0945
    (B : Submodule k V) (b : Basis I k (V ⧸ B))
    (Y : F → V) (s : F → k) (hs : Function.Injective s)
    (a : H → F) (colour : H → I) (e : I ↪ F) (anchor : I)
    (hb : ∀ i, B.mkQ (Y (e i)) = b i)
    (ha : ∀ h, B.mkQ (Y (a h)) = b (colour h))
    (h : H) :
    Function.Surjective (Fintype.linearCombination k (fun l :
        Unit ⊕ {i : I // i ≠ anchor} =>
      B.mkQ (Sum.elim (fun _ => Y (a h))
        (fun i => easyOriginalDivided0945 Y s a h
          (Pi.single (e i) 1 - Pi.single (e anchor) 1)) l))) := by
  let u : I → V := Y ∘ e
  have hRead (i : {i : I // i ≠ anchor}) :
      easyOriginalDivided0945 Y s a h
          (Pi.single (e i) 1 - Pi.single (e anchor) 1) = u i - u anchor := by
    have hq (j : F) :
        (if j = a h then 1 else (s j - s (a h)) / (s j - s (a h))) = 1 := by
      by_cases hj : j = a h
      · simp [hj]
      · simp [hj, div_self (sub_ne_zero.mpr fun he => hj (hs he))]
    simp only [easyOriginalDivided0945,hq,mul_one,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    rw [← Fintype.linearCombination_apply,← Fintype.linearCombination_apply]
    simp [Fintype.linearCombination_apply_single,u]
  have he :
      (fun l : Unit ⊕ {i : I // i ≠ anchor} =>
        B.mkQ (Sum.elim (fun _ => Y (a h))
          (fun i => easyOriginalDivided0945 Y s a h
            (Pi.single (e i) 1 - Pi.single (e anchor) 1)) l)) =
      (fun l => B.mkQ (easyQuotientBank0945 u anchor colour h l)) := by
    funext l
    cases l with
    | inl _ => exact (ha h).trans (hb (colour h)).symm
    | inr i =>
      change B.mkQ (easyOriginalDivided0945 Y s a h (Pi.single (e i) 1 - Pi.single (e anchor) 1)) = B.mkQ (u i - u anchor)
      exact congrArg B.mkQ (hRead i)
  rw [he]
  exact easy_quotient_bank_onto0945 B b u hb anchor colour h

#print axioms easy_actual_slots_onto0945
end RectangularH3.X2
