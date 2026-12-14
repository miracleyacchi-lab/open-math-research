import SharedLabels

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments MvPolynomial
noncomputable section
variable {B L I : Type} [Fintype B] [Fintype L] [Fintype I]
 [DecidableEq B] [DecidableEq L] [DecidableEq I]


set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def pin (p : Nodes B L → Prop) [DecidablePred p] (a : Params B L → ℂ)
    (n : Nodes B L) (g : B ⊕ L) : ℂ :=
  if p n then (if n.1=g then 1 else 0) else a (n,g)

def pinPoly (x : Nodes B L → ℂ) (p : Nodes B L → Prop) [DecidablePred p] :
    Matrix (Nodes B L) (Nodes B L) (FieldPoly B L) :=
  fun i j => (if p i then C (if i.1=j.1 then 1 else 0) else X (i,j.1)) *
    C ((x i)⁻¹*(x i)^j.2.val)

omit [Fintype B] [Fintype L] in
theorem eval_pinPoly (x : Nodes B L → ℂ) (p : Nodes B L → Prop) [DecidablePred p]
    (a : Params B L → ℂ) :
    (pinPoly x p).map (eval a)=evaluation lengths 1 x (pin p a) := by
  ext i j
  by_cases h : p i <;> simp only [Matrix.map_apply,pinPoly,pin,h,if_true,if_false,
    map_mul,eval_X,eval_C,evaluation] <;> ring

def sample (b : I → B) (k : I → Nodes B L → ℂ)
    (E : Matrix (Nodes B L) (Nodes B L) ℂ) : Matrix (Nodes B L) I ℂ :=
  fun v t => k t v * E v (highNode (b t) 1)

def numPin (E : Matrix (Nodes B L) (Nodes B L) (FieldPoly B L))
    (b : I → B) (k : I → Nodes B L → ℂ) :
    Matrix (Nodes B L) I (FieldPoly B L) :=
  E.adjugate * Matrix.of fun v t => C (k t v) * E v (highNode (b t) 1)

omit [Fintype I] [DecidableEq I] in
theorem eval_numPin (E : Matrix (Nodes B L) (Nodes B L) (FieldPoly B L))
    (b : I → B) (k : I → Nodes B L → ℂ)
    (α : Params B L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hv : V*E.map (eval α)=1) :
    (numPin E b k).map (eval α) =
      eval α E.det • (V*sample b k (E.map (eval α))) := by
  have hadj:E.adjugate.map (eval α)=eval α E.det • V := by
    have hEV:E.map (eval α)*V=1 := mul_eq_one_comm.mp hv
    have hm := (eval α).map_adjugate E
    simp only [RingHom.mapMatrix_apply] at hm
    rw [hm]
    have hd : eval α E.det=(E.map (eval α)).det := by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hd]
    calc
      _ = (E.map (eval α)).adjugate*(E.map (eval α)*V) := by rw [hEV,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  unfold numPin
  rw [Matrix.map_mul,hadj,Matrix.smul_mul]
  congr 2
  ext i j
  simp [sample,Matrix.map_apply]
theorem pinned_pick (p : Nodes B L → Prop) [DecidablePred p] (x : Nodes B L → ℂ) (hx : Function.Injective x) (hn : ∀ t,x t≠0) :
    ∃ Q : FieldPoly B L, Q≠0 ∧ ∀ a,eval a Q≠0 →
      ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ, V*(pinPoly x p).map (eval a)=1 ∧
       (FiniteDeformation.stack ((pickRows (B:=B) (L:=L))*V) ((pickRows (B:=B) (L:=L))*V*diagonal x)).rank=2*Fintype.card (Out B L) := by
  classical
  let E := pinPoly x p
  let S : Matrix (Out B L) (Nodes B L) (FieldPoly B L) := pickRows.map C
  let a₀ : Params B L → ℂ := fun q =>
    EvaluationChart.supportWeights lengths 1 (Equiv.refl (Nodes B L)) q.1 q.2
  obtain ⟨V₀,hV₀⟩ := EvaluationChart.support_left_inverse lengths 1 (Equiv.refl (Nodes B L)) x hx hn
  have hV : V₀*E.map (eval a₀)=1 := by
    have he : pin p a₀ = EvaluationChart.supportWeights lengths 1 (Equiv.refl (Nodes B L)) := by
      funext n g
      by_cases e : n.1=g <;> simp [pin,a₀,EvaluationChart.supportWeights,e]
    rw [eval_pinPoly,he]
    exact hV₀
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

def PinnedChart (p : Nodes B L → Prop) [DecidablePred p] (x : Nodes B L → ℂ) (b : I → B) (k : I → Nodes B L → ℂ) : Prop :=
  ∃ Q : FieldPoly B L, Q≠0 ∧ ∀ a,eval a Q≠0 →
    ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ, V*(pinPoly x p).map (eval a)=1 ∧
      (FiniteDeformation.stack ((pickRows (B:=B) (L:=L))*V) ((pickRows (B:=B) (L:=L))*V*diagonal x)).rank=2*Fintype.card (Out B L) ∧
      ∀ M : Matrix (Out B L) I ℂ, ∃ F : Reader B L, Fixed F ∧
        F*(V*sample b k ((pinPoly x p).map (eval a)))=M


theorem pinned_open (p : Nodes B L → Prop) [DecidablePred p] (x : Nodes B L → ℂ) (b : I → B) (k : I → Nodes B L → ℂ)
    (hx : Function.Injective x) (hn : ∀ t,x t≠0)
    (α : Params B L → ℂ) (V₀ : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hv : V₀*(pinPoly x p).map (eval α)=1)
    (H : Matrix I (Nodes B L) ℂ) (hc : KernelColumns H)
    (hp : H*(V₀*sample b k ((pinPoly x p).map (eval α)))=1) :
    PinnedChart p x b k := by
  classical
  let E := pinPoly x p
  let K := H.map (C : ℂ →+* FieldPoly B L)*numPin E b k
  have e (a : Params B L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
      (ha : V*E.map (eval a)=1) :
      eval a K.det=(eval a E.det)^(Fintype.card I)*
      (H*(V*sample b k (E.map (eval a)))).det := by
    have hh : (H.map (C : ℂ →+* FieldPoly B L)).map (eval a)=H := by ext; simp
    unfold K
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hh,eval_numPin E b k a V ha,
      Matrix.mul_smul,Matrix.det_smul]
  obtain ⟨Q,hQ,hq⟩ := pinned_pick p x hx hn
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
  let W := V*sample b k (E.map (eval a))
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

#print axioms pinned_pick
#print axioms pinned_open
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
