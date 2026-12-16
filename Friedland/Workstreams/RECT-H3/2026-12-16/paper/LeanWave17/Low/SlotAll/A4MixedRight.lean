import A4MixedLines

namespace RectangularH3.OneSided.Twin.Mixed
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem spare_balance (d : Fin 2) (i₀ : T) (f : OneTail T → ℂ) (hd : donors f)
    (h : markFirst (mask g d (values 1 i₀)) none f=0) :
    (∑ i : T, markFirst (mask g d (values 1 i₀)) (some (cell d 1 i)) f) +
      (if d=0 then f extra + f extra else 0) = 0 := by
  let v := mask g d (values 1 i₀)
  have ht : ∑ j, markFirst v j f=0 := by
    unfold markFirst sharedDot
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    rw [← Finset.sum_mul,shared_relation,zero_mul]
  have hn : markFirst v none f=0 := h
  rw [Fintype.sum_option,hn,zero_add,Fintype.sum_sum_type,Fintype.sum_prod_type] at ht
  have ex : markFirst v (some extra) f = if d=0 then f extra + f extra else 0 := by
    unfold v markFirst
    rw [mask_some]
    by_cases hh : d=0
    · subst d
      rw [if_pos (show g (T:=T) extra=0 from rfl),if_pos rfl]
      change sharedDot (pAxis extra + pAxis extra) f = _
      simp [sharedDot,pAxis,add_mul,ite_mul,Finset.sum_add_distrib]
    · rw [if_neg (show g (T:=T) extra≠d from Ne.symm hh),if_neg hh]
      simp [sharedDot]
  have H : ∑ j : Unit, markFirst v (some (.inr j)) f =
      (if d=0 then f extra + f extra else 0) := by
    rw [Fintype.sum_unique]
    exact ex
  rw [H,Finset.sum_eq_single d] at ht
  · rw [Fintype.sum_prod_type,Fin.sum_univ_two] at ht
    have hdon (i : T) : markFirst v (some (cell d 0 i)) f=0 := by
      unfold v markFirst
      rw [mask_some,if_pos (show g (cell d 0 i)=d from rfl)]
      change sharedDot (pAxis (cell 1 d i)) f = 0
      simp [sharedDot,pAxis,ite_mul,hd d i]
    have hz : ∑ i : T, markFirst v (some (.inl (d,0,i))) f=0 :=
      Finset.sum_eq_zero (fun i _ => hdon i)
    rw [hz,zero_add] at ht
    exact ht
  · intro d' _ hne
    apply Finset.sum_eq_zero
    rintro ⟨w,i⟩ _
    unfold v markFirst
    rw [mask_some,if_neg (show g (T:=T) (.inl (d',w,i))≠d from hne)]
    simp [sharedDot]
  · simp

theorem spare_ends (d : Fin 2) (i₀ : T) (f : OneTail T → ℂ) (hd : donors f)
    (hr : regular (flip d) i₀ f)
    (h : markFirst (mask g d (values 1 i₀)) none f=0) : f extra=0 := by
  have hs := spare_balance d i₀ f hd h
  have hc (i : T) : markFirst (mask g d (values 1 i₀)) (some (cell d 1 i)) f =
      if i=i₀ then (if d=0 then -f extra else f extra) else 0 := by
    rw [line]
    have h₀ := hr i
    by_cases hi : i=i₀
    · fin_cases d <;> simp [flip,hi] at h₀ ⊢
      · exact eq_neg_of_add_eq_zero_left h₀
      · rw [h₀]
    · simpa [hi] using h₀
  simp_rw [hc] at hs
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at hs
  fin_cases d <;> simpa using hs

theorem right (i₀ : T) (s : Option (OneTail T) → ℂ) (hs : Function.Injective s)
    (lam : OneTail T → ℂ) (hl : Function.Injective lam) :
    Kills g tag weight 1 s lam (values 1 i₀) := by
  intro f h₀ h₁ h₂
  have ha := ordinary 1 i₀ f lam h₀ h₁
  have hb := donated 1 i₀ f s hs h₂
  have hc (d : Fin 2) : col f (flip d) extra=0 := by
    apply spare_ends d i₀ _ (hb _) (ha _).1
    have h := h₀ d none rfl
    rwa [mix_spare] at h
  funext ⟨k,p⟩
  fin_cases k
  · exact congrFun (close 0 i₀ _ lam hl (ha 0) (hb 0) (hc 1)) p
  · exact congrFun (close 1 i₀ _ lam hl (ha 1) (hb 1) (hc 0)) p

#print axioms right
end
end RectangularH3.OneSided.Twin.Mixed
