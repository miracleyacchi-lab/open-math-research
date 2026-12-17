import SixOneShortTail135

/-! G49A §1.2: exact outgoing kernel support when a short first bin
is followed by a long second bin. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {ell : ℕ} [NeZero ell]

theorem shifted_wrapping_tail (v : Fin ell) (u a : Fin ell → F)
    (hv : ell≤v.val+v.val)
    (hgap : ∀ i : Fin ell, ell-v.val≤i.val → i.val<v.val → a i=0) :
    lowerTail (v.val+v.val-ell) (cutShift v u a) := by
  intro j hj
  let i := j-v
  have he : i+v=j := sub_add_cancel j v
  rw [← he,cutShift_apply_add]
  by_cases hi : i.val+v.val<ell
  · have hj' : j.val=i.val+v.val := by rw [← he,Fin.val_add,Nat.mod_eq_of_lt hi]
    omega
  · have hge : ell≤i.val+v.val := Nat.le_of_not_gt hi
    have hlt : i.val+v.val-ell<ell := by omega
    have hj' : j.val=i.val+v.val-ell := by
      rw [← he,Fin.val_add,Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt]
    rw [hgap i (by omega) (by omega),mul_zero]

private theorem bin_coeff_product (u : F) (g : Polynomial F) (e k : ℕ) :
    (C u*X^e*g).coeff k = if e≤k then u*g.coeff (k-e) else 0 := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp

theorem long_bin_exact_boundary
    (v : Fin ell) (u : Fin ell → F) (hu : ∀ j,u j≠0) {q : ℕ} (hq : 0<q)
    (hv : ell≤v.val+v.val)
    (g : Fin ell → Polynomial F)
    (hwidth : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g j).natDegree<q+2)
    (hin : lowerTail v.val
      (fun j => ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g j).coeff 0)) :
    let f := (binH (Equiv.addRight v) u (splitExp q v)).mulVec g
    let d (j : Fin ell) := (f j).coeff (q+1)
    lowerTail (v.val+v.val-ell) d ∧ (d=0 → g=0) := by
  dsimp only
  let H := binH (Equiv.addRight v) u (splitExp q v)
  let f := H.mulVec g
  let a (i : Fin ell) :=
    if i.val<ell-v.val then (g i).coeff 1 else (g i).coeff 0
  have hep (i : Fin ell) : 0<splitExp q v i := by unfold splitExp; split <;> omega
  have he := binH_degree (Equiv.addRight v) u (splitExp q v) hu hep g
      (show 0<q+2 by omega) hwidth
  have hgshort (i : Fin ell) : (g i).natDegree < 2 := by
    rcases he i with hz|hz
    · simp [hz]
    · have hh : q≤splitExp q v i := by unfold splitExp; split <;> omega
      omega
  have hgconst (i : Fin ell) (hi : ell-v.val≤i.val) : g i=C ((g i).coeff 0) := by
    rcases he i with hz|hz
    · simp [hz]
    · simp only [splitExp,if_neg (not_lt.mpr hi)] at hz
      exact eq_C_of_natDegree_le_zero (by omega)
  have hfstep (i : Fin ell) :
      f (i+v) = g (i+v) + C (u i)*X^(splitExp q v i)*g i :=
    binH_apply (Equiv.addRight v) u (splitExp q v) g i
  have hc (j : Fin ell) : (f j).coeff 0=(g j).coeff 0 := by
    let i := j-v
    have h := congrArg (fun p : Polynomial F => p.coeff 0) (hfstep i)
    have heq : i+v=j := sub_add_cancel j v
    rw [heq, coeff_add,bin_coeff_product] at h
    have hn : ¬splitExp q v i≤0 := by have := hep i; omega
    simpa [hn] using h
  have hc0 (j : Fin ell) (hj : j.val<v.val) : (g j).coeff 0=0 :=
    (hc j).symm.trans (hin j hj)
  have hd : (fun j => (f j).coeff (q+1)) = cutShift v u a := by
    funext j
    let i := j-v
    have h := congrArg (fun p : Polynomial F => p.coeff (q+1)) (hfstep i)
    have heq : i+v=j := sub_add_cancel j v
    rw [heq, coeff_add,coeff_eq_zero_of_natDegree_lt (show (g j).natDegree<q+1 by
      have := hgshort j; omega),zero_add,bin_coeff_product] at h
    change (f j).coeff (q+1) = u i*a i
    by_cases hi : i.val<ell-v.val
    · have hh : q≤q+1 := by omega
      have hsub : q+1-q=1 := by omega
      simpa [splitExp,a,hi,hh,hsub] using h
    · simp [a,hi,splitExp] at h ⊢
      exact h
  change lowerTail (v.val+v.val-ell) (fun j => (f j).coeff (q+1)) ∧
    ((fun j => (f j).coeff (q+1))=0 → g=0)
  rw [hd]
  constructor
  · apply shifted_wrapping_tail v u a hv
    intro i hilo hihi
    simp [a,not_lt.mpr hilo,hc0 i hihi]
  · intro hh
    have hshift0 : cutShift v u (0 : Fin ell → F)=0 := by funext i; simp [cutShift]
    have ha0 := cutShift_injective v u hu (hh.trans hshift0.symm)
    funext i
    change g i = 0
    by_cases hi : i.val<ell-v.val
    · have hz0 := hc0 i (by omega)
      have hz1 : (g i).coeff 1=0 := by simpa [a,hi] using congrFun ha0 i
      ext k
      by_cases hk : k<2
      · have hk' : k=0 ∨ k=1 := by omega
        rcases hk' with rfl|rfl
        · rw [hz0,coeff_zero]
        · rw [hz1,coeff_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (show (g i).natDegree<k by
          have := hgshort i; omega),coeff_zero]
    · rw [hgconst i (Nat.le_of_not_gt hi)]
      have hh : (g i).coeff 0=0 := by simpa [a,hi] using congrFun ha0 i
      rw [hh,map_zero]

/-- The short/long split injects into the remaining legal tail also in
the wrapping case, rather than into an unrestricted third-axis vector. -/
theorem short_long_bins_tail
    (v : Fin ell) (u : Fin ell → F) (hu : ∀ j,u j≠0) {q : ℕ}
    (hq : 0<q) (hv : ell≤v.val+v.val)
    (g₁ g₂ : Fin ell → Polynomial F)
    (h₁ : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₁ j).natDegree<q+1)
    (h₂ : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₂ j).natDegree<q+2)
    (hl : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₁ j).coeff q =
      ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₂ j).coeff 0) :
    let out (j : Fin ell) := ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₂ j).coeff (q+1)
    lowerTail (v.val+v.val-ell) out ∧ (out=0 → g₁=0 ∧ g₂=0) := by
  let H := binH (Equiv.addRight v) u (splitExp q v)
  let c₁ (j : Fin ell) := (H.mulVec g₁ j).coeff 0
  let c₂ (j : Fin ell) := (H.mulVec g₂ j).coeff 0
  obtain ⟨hg₁,hhi₁,hd₁⟩ := short_bin_exact_boundary v u hu hq g₁ h₁
  have hmid : c₂=cutShift v u c₁ := (funext hl).symm.trans hd₁
  have hin : lowerTail v.val c₂ := by
    rw [hmid]
    simpa using shifted_lower_tail v u c₁ (l := 0) (by intro i hi; omega) hhi₁
  obtain ⟨ht,hz⟩ := long_bin_exact_boundary v u hu hq hv g₂ h₂ hin
  refine ⟨ht,fun hh => ?_⟩
  have h₂z := hz hh
  have c₂z : c₂=0 := by funext j; simp [c₂,h₂z]
  have hshift0 : cutShift v u (0 : Fin ell → F)=0 := by funext j; simp [cutShift]
  have h₁c := cutShift_injective v u hu (hmid.symm.trans (c₂z.trans hshift0.symm))
  change ∀ j, g₁ j=C (c₁ j) at hg₁
  rw [h₁c] at hg₁
  refine ⟨funext fun j => ?_,h₂z⟩
  simpa using hg₁ j

#print axioms long_bin_exact_boundary
#print axioms short_long_bins_tail
end
end RectangularH3.FirstAxes.SixOne
