import A4MixedLines

namespace RectangularH3.OneSided.Twin.Mixed
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem extra_line (i₀ : T) (f : OneTail T → ℂ) :
    markFirst (mask g 0 (values 0 i₀)) (some extra) f = f extra + f (cell 0 0 i₀) := by
  unfold markFirst
  rw [mask_some,if_pos (show g (T:=T) extra=0 from rfl)]
  change sharedDot (pAxis extra + pAxis (cell 0 0 i₀)) f = _
  simp [sharedDot,pAxis,add_mul,ite_mul,Finset.sum_add_distrib]

theorem coupled (i₀ : T) (f lam : OneTail T → ℂ) (hl : Function.Injective lam)
    (h₀ : markFirst (mask g 0 (values 0 i₀)) (some extra) f=0)
    (h₁ : markSecond (mask g 0 (values 0 i₀)) lam (some extra) f=0) :
    f extra=0 ∧ f (cell 0 0 i₀)=0 := by
  rw [extra_line] at h₀
  rw [as_weighted,extra_line] at h₁
  exact pair_kernel (fun he : lam extra=lam (cell 0 0 i₀) => by cases hl he) h₀ h₁

omit [Fintype T] in
theorem free_tail (i₀ : T) (f lam : OneTail T → ℂ) (hl : Function.Injective lam)
    (h : regular 1 i₀ f ∧ regular 1 i₀ (weighted lam f)) (hx : f (cell 0 0 i₀)=0) :
    f extra=0 := by
  have h₀ : f (cell 0 1 i₀)+f extra=0 := by simpa [hx] using h.1 i₀
  have h₁ : lam (cell 0 1 i₀)*f (cell 0 1 i₀)+lam extra*f extra=0 := by
    simpa [hx,weighted] using h.2 i₀
  exact (pair_kernel (fun he : lam (cell 0 1 i₀)=lam extra => by cases hl he) h₀ h₁).2

theorem left (i₀ : T) (s : Option (OneTail T) → ℂ) (hs : Function.Injective s)
    (lam : OneTail T → ℂ) (hl : Function.Injective lam) :
    Kills g tag weight 0 s lam (values 0 i₀) := by
  intro f h₀ h₁ h₂
  have ha := ordinary 0 i₀ f lam h₀ h₁
  have hb := donated 0 i₀ f s hs h₂
  have h0 := h₀ 0 (some extra) rfl
  have h1 := h₁ 0 (some extra) rfl
  rw [mix_extra] at h0 h1
  obtain ⟨hc,hd⟩ := coupled i₀ (col f 0+col f 1) lam hl h0 h1
  have h4 := (ordinary_kill 0 i₀ (col f 0) lam hl (ha 0) i₀ (Or.inl (by decide))).1
  have h5 : col f 1 (cell 0 0 i₀)=0 := by simpa [h4] using hd
  have h6 := free_tail i₀ _ lam hl (ha 1) h5
  have h7 : col f 0 extra=0 := by simpa [h6] using hc
  funext ⟨k,p⟩
  fin_cases k
  · exact congrFun (close 0 i₀ _ lam hl (ha 0) (hb 0) h7) p
  · exact congrFun (close 1 i₀ _ lam hl (ha 1) (hb 1) h6) p

#print axioms left
end
end RectangularH3.OneSided.Twin.Mixed
