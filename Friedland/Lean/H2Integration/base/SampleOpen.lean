import FittedGeneric

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments MvPolynomial
noncomputable section
variable {B L I : Type} [Fintype B] [Fintype L] [Fintype I]
 [DecidableEq B] [DecidableEq L] [DecidableEq I]

def pickRows : Reader B L := Matrix.of fun o n => if rowIndex lengths 1 o=n then 1 else 0

omit [Fintype B] [Fintype L] in
theorem pick_fixed : Fixed (pickRows (B:=B) (L:=L)) := by
  refine ⟨fun o i => if_neg (row_ne_col _ _ _ _),fun o i => if_neg (row_ne_one _ _ _ _),?_,?_⟩
  · intro o i
    simp [pickRows,(row_injective lengths 1).eq_iff]
  · intro o i
    simp [pickRows,(row_injective lengths 1).eq_iff]

theorem pick_mul (V : Matrix (Nodes B L) (Nodes B L) ℂ) :
    (pickRows (B:=B) (L:=L))*V=projection lengths 1 V := by
  ext
  simp [pickRows,projection,Matrix.mul_apply]

set_option maxHeartbeats 1000000 in
theorem pick_open (x : Nodes B L → ℂ) (hx : Function.Injective x) (hn : ∀ t,x t≠0) :
    ∃ Q : FieldPoly B L, Q≠0 ∧ ∀ a,eval a Q≠0 →
      ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ, V*(evalPoly x).map (eval a)=1 ∧
       (FiniteDeformation.stack ((pickRows (B:=B) (L:=L))*V) ((pickRows (B:=B) (L:=L))*V*diagonal x)).rank=2*Fintype.card (Out B L) := by
  classical
  let E := evalPoly x
  let S : Matrix (Out B L) (Nodes B L) (FieldPoly B L) := pickRows.map C
  let a₀ : Params B L → ℂ := fun q =>
    EvaluationChart.supportWeights lengths 1 (Equiv.refl (Nodes B L)) q.1 q.2
  obtain ⟨V₀,hV₀⟩ := EvaluationChart.support_left_inverse lengths 1 (Equiv.refl (Nodes B L)) x hx hn
  have hV : V₀*E.map (eval a₀)=1 := by rw [eval_evalPoly];exact hV₀
  have hdet : eval a₀ E.det≠0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hV
  have he (a) : S.map (eval a)=pickRows := by ext; simp [S]
  obtain ⟨P,hP,hbound⟩ := GenericRankOpen.rank_bound_polynomial
    (LeftRankOpen.prescribedStackPoly E S x) a₀
  refine ⟨E.det*P,mul_ne_zero (fun h => hdet (by rw [h,map_zero])) hP,?_⟩
  intro a ha
  rw [map_mul] at ha
  obtain ⟨hd,hp⟩ := mul_ne_zero_iff.mp ha
  have hd' : (E.map (eval a)).det≠0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hd
  let V := (E.map (eval a))⁻¹
  have hv : V*E.map (eval a)=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd')
  have h := hbound a hp
  rw [LeftRankOpen.eval_prescribedStackPoly E S x a₀ V₀ hV,
    LeftRankOpen.eval_prescribedStackPoly E S x a V hv,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdet),
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd),
    he,he,pick_mul V₀] at h
  have h₀ := LeftStackedRank.left_stack_full_rank lengths (Equiv.refl (Nodes B L)) x hn V₀ hV₀
  refine ⟨V,hv,le_antisymm ?_ (h₀.symm.le.trans h)⟩
  exact (Matrix.rank_le_card_height _).trans (by rw [Fintype.card_sum,two_mul])

omit [Fintype B] [Fintype L] [DecidableEq I] in
theorem fixed_add (F : Reader B L) (H : Matrix I (Nodes B L) ℂ)
    (h : Fixed F) (hc : KernelColumns H) (D : Matrix (Out B L) I ℂ) :
    Fixed (F+D*H) := by
  have hz (o n) (hn : ∀ j,H j n=0) : (F+D*H) o n=F o n := by
    simp [Matrix.mul_apply,hn]
  exact ⟨fun o i => (hz o _ (fun j => hc.1 j i)).trans (h.1 o i),
    fun o i => (hz o _ (fun j => hc.2.1 j i)).trans (h.2.1 o i),
    fun o i => (hz o _ (fun j => hc.2.2.1 j i)).trans (h.2.2.1 o i),
    fun o i => (hz o _ (fun j => hc.2.2.2 j i)).trans (h.2.2.2 o i)⟩

def VariableChart (x : Nodes B L → ℂ) (lam : I → ℂ) : Prop :=
  ∃ Q : FieldPoly B L, Q≠0 ∧ ∀ a,eval a Q≠0 →
    ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ, V*(evalPoly x).map (eval a)=1 ∧
      (FiniteDeformation.stack ((pickRows (B:=B) (L:=L))*V) ((pickRows (B:=B) (L:=L))*V*diagonal x)).rank=2*Fintype.card (Out B L) ∧
      ∀ M : Matrix (Out B L) (B × I) ℂ, ∃ F : Reader B L, Fixed F ∧
        F*(V*Wsample x lam ((evalPoly x).map (eval a)))=M

set_option maxHeartbeats 1000000 in
theorem sample_open (x : Nodes B L → ℂ) (lam : I → ℂ)
    (hx : Function.Injective x) (hn : ∀ t,x t≠0)
    (α : Params B L → ℂ) (V₀ : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hv : V₀*(evalPoly x).map (eval α)=1)
    (H : Matrix (B × I) (Nodes B L) ℂ) (hc : KernelColumns H)
    (hp : H*(V₀*Wsample x lam ((evalPoly x).map (eval α)))=1) :
    VariableChart x lam := by
  classical
  let E := evalPoly x
  let K := H.map (C : ℂ →+* FieldPoly B L)*numerator x lam
  have e (a : Params B L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
      (ha : V*E.map (eval a)=1) :
      eval a K.det=(eval a E.det)^(Fintype.card (B × I))*
      (H*(V*Wsample x lam (E.map (eval a)))).det := by
    have hh : (H.map (C : ℂ →+* FieldPoly B L)).map (eval a)=H := by ext; simp
    unfold K
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hh,eval_num x lam a V ha,
      Matrix.mul_smul,Matrix.det_smul]
  obtain ⟨Q,hQ,hq⟩ := pick_open x hx hn
  have h₀ : K.det≠0 := by
    have hd : eval α E.det≠0 := by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
      exact Matrix.det_ne_zero_of_left_inverse hv
    intro hh
    have he := e α V₀ hv
    rw [hh,map_zero,hp,Matrix.det_one,mul_one] at he
    exact pow_ne_zero _ hd he.symm
  refine ⟨Q*K.det,mul_ne_zero hQ h₀,?_⟩
  intro a ha
  rw [map_mul] at ha
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
  obtain ⟨V,hV,hr⟩ := hq a h₁
  rw [e a V hV] at h₂
  let W := V*Wsample x lam (E.map (eval a))
  have hu : IsUnit (H*W).det := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp h₂).2
  refine ⟨V,hV,hr,?_⟩
  intro M
  let D := (M-(pickRows (B:=B) (L:=L))*W)*(H*W)⁻¹
  refine ⟨(pickRows (B:=B) (L:=L))+D*H,fixed_add _ _ pick_fixed hc D,?_⟩
  change ((pickRows (B:=B) (L:=L))+D*H)*W=M
  rw [Matrix.add_mul,Matrix.mul_assoc D]
  unfold D
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  abel

end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
