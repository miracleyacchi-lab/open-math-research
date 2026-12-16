import SinglePivot
import PivotLines

/-! Receiver sums depend only on their sets of labels, and overlapping
independent incidence equations give genuine one-dimensional pivots. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {A B R S T : Type*} [Fintype A] [Fintype B] [Fintype S] [Fintype T]
variable [DecidableEq A] [DecidableEq B] [DecidableEq S]
variable {z : Vars A B R → ℂ}

omit [Fintype T] [DecidableEq S] in
theorem normal_le_sum (s : S → R) (t : S) : normal z (s t) ≤ normalSum z s := by
  classical
  intro F hF
  let u : NormalList z s := fun q => if h : q=t then h.symm ▸ (⟨F,hF⟩ : normal z (s t)) else 0
  have hu (q : S) : (u q).val = if q=t then F else 0 := by
    by_cases hq : q=t
    · subst q; simp [u]
    · simp [u,hq]
  refine ⟨u,?_⟩
  change (∑ q, (u q).val) = F
  simp only [hu,Finset.sum_ite_eq',Finset.mem_univ,if_true]

omit [DecidableEq S] in
theorem normalSum_le_of_range (s : S → R) (t : T → R) (h : Set.range s ⊆ Set.range t) :
    normalSum z s ≤ normalSum z t := by
  rintro _ ⟨u,rfl⟩
  apply (normalSum z t).sum_mem
  intro q _
  obtain ⟨r,hr⟩ := h ⟨q,rfl⟩
  exact normal_le_sum t r (hr.symm ▸ (u q).property)

omit [DecidableEq S] in
theorem normalSum_eq_of_range (s : S → R) (t : T → R) (h : Set.range s = Set.range t) :
    normalSum z s = normalSum z t :=
  le_antisymm (normalSum_le_of_range s t h.subset) (normalSum_le_of_range t s h.symm.subset)

omit [Fintype T] [DecidableEq S] in
theorem direct_nodup (s : S → R) (h : Direct s (Xat z) (Yat z))
    (hK : ∀ t, normal z (s t) ≠ ⊥) : Function.Injective s := by
  classical
  intro u v huv
  by_contra hne
  obtain ⟨w,hw,hw0⟩ := (Submodule.ne_bot_iff _).mp (hK u)
  let f : S → B → A → ℂ := fun t j i =>
    if t=u then w (j,i) else if t=v then -w (j,i) else 0
  have hf (t : S) : Ann (Xat z) (Yat z) (s t) (f t) := by
    by_cases hu : t=u
    · subst t
      simpa [f] using (normal_iff z _ _).mp hw
    by_cases hv : t=v
    · subst t
      have hv' : -w ∈ normal z (s v) := (normal z (s v)).neg_mem (huv ▸ hw)
      simpa [f,hu,Pi.neg_apply] using (normal_iff z _ _).mp hv'
    · have hz : f t = 0 := by funext j i; simp [f,hu,hv]
      rw [hz]
      exact ann_zero (Xat z) (Yat z) (s t)
  have hs (j : B) (i : A) : ∑ t, f t j i = 0 := by
    have he (t : S) : f t j i = (if t=u then w (j,i) else 0) +
        (if t=v then -w (j,i) else 0) := by
      by_cases ht : t=u
      · subst t; simp [f,hne]
      · simp [f,ht]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,add_neg_cancel]
  apply hw0
  funext ⟨j,i⟩
  simpa [f] using congrFun (congrFun (h f hf hs u) j) i

omit [Fintype T] [DecidableEq S] in
theorem line_dim_lower (s : S → R) (p : R)
    (hW : Module.finrank ℂ (radSpace z) ≤ 2*Fintype.card S+1)
    (hS : 2*Fintype.card S ≤ Module.finrank ℂ (normalSum z s))
    (hp : 2 ≤ Module.finrank ℂ (normal z p)) :
    1 ≤ Module.finrank ℂ (pivotLine z p s) := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (normal z p) (normalSum z s)
  have hle := (Submodule.finrank_mono (sup_le (normal_le_rad z p) (normalSum_le_rad z s))).trans hW
  change _ + Module.finrank ℂ (pivotLine z p s) = _ at hh
  omega

omit [Fintype T] [DecidableEq S] in
theorem overlap_lines (s : Fin 2 → S → R) (p : R)
    (hG : GaleDirect (doubleTag s p) doubleWeight (Xat z) (Yat z))
    (hW : Module.finrank ℂ (radSpace z) ≤ 2*Fintype.card S+1)
    (hN : ∀ q, Module.finrank ℂ (normal z q) = 2) :
    (∀ i, Module.finrank ℂ (pivotLine z p (s i)) = 1) ∧
      Disjoint (pivotLine z p (s 0)) (pivotLine z p (s 1)) := by
  have hlo (i : Fin 2) := line_dim_lower (s i) p hW
    (normalSum_ge z (s i) (double_direct hG i) (fun t => (hN (s i t)).ge)) (hN p).ge
  have hd := disjoint_of_double hG
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq (pivotLine z p (s 0)) (pivotLine z p (s 1))
  rw [disjoint_iff.mp hd,finrank_bot,add_zero] at hDim
  have hle : Module.finrank ℂ (pivotLine z p (s 0) ⊔ pivotLine z p (s 1) : Submodule ℂ _) ≤ 2 :=
    (Submodule.finrank_mono (sup_le inf_le_left inf_le_left)).trans (hN p).le
  refine ⟨fun i => ?_,hd⟩
  have h0 := hlo 0
  have h1 := hlo 1
  have h₀ : Module.finrank ℂ (pivotLine z p (s 0)) = 1 := by omega
  have h₁ : Module.finrank ℂ (pivotLine z p (s 1)) = 1 := by omega
  fin_cases i
  · exact h₀
  · exact h₁

omit [Fintype T] [DecidableEq S] in
theorem oneTag_inj_of_line (s : S → R) (p : R)
    (hd : Direct s (Xat z) (Yat z)) (hN : ∀ q, Module.finrank ℂ (normal z q) = 2)
    (hL : Module.finrank ℂ (pivotLine z p s) = 1) : Function.Injective (oneTag s p) := by
  have hinj := direct_nodup s hd (fun t he => by
    have hh := hN (s t)
    rw [he,finrank_bot] at hh
    omega)
  have hp (t : S) : s t ≠ p := by
    intro ht
    have h₁ : normal z p ≤ normalSum z s := ht ▸ normal_le_sum s t
    have h₂ : normal z p ≤ pivotLine z p s := le_inf le_rfl h₁
    have he := Submodule.finrank_mono h₂
    rw [hN p,hL] at he
    omega
  rintro (t|⟨⟩) (u|⟨⟩) h
  · exact congrArg Sum.inl (hinj h)
  · exact (hp t h).elim
  · exact (hp u h.symm).elim
  · rfl

#print axioms overlap_lines
#print axioms oneTag_inj_of_line
end
end RectangularH3.Gale
