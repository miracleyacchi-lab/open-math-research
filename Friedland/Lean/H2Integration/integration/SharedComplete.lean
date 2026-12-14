import ExtraComplete

/-! Completion of the single shared pole and the two Fourier rank calculations.
The remaining multiple-pole realization is the hypothesis Opposite. -/


/-! Shared poles, §2.  The terminal coefficient on each high group
is nonzero for the rational column.  This argument uses the inverse
equations, including the column of exponent -1. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart ProjectedOwners
  OrderedPathWitness MvPolynomial LeftRankOpen ActualSupportRank
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 7800

theorem rational_last {I:Type} [Fintype I] (z v:I→ℂ) (m:ℕ) (hm:1 ≤ m)
    (hz:Function.Injective z) (hsize:Fintype.card I=m+1)
    (w:ℂ) (hw:w≠0) (hzw:∀ i,z i≠w)
    (hv:∀ j:ℕ,j ≤ m → (∑ i,v i*z i^j) = if m=j then 1 else 0) :
    ∑ i,v i*z i*(z i-w)⁻¹≠0 := by
  let u:=fun i => v i*(z i-w)⁻¹
  have rel (j:ℕ) : (∑ i,u i*z i^(j+1))=(∑ i,v i*z i^j)+w*(∑ i,u i*z i^j):=by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh:=sub_ne_zero.mpr (hzw i)
    unfold u
    field_simp
    ring
  intro he
  have hz₁ : (∑ i,u i*z i^(0+1))=0:=by
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    simp only [u]
    ring
  rw [rel,hv 0 (by omega),if_neg (show m≠0 by omega),zero_add] at hz₁
  have hz₀ := (mul_eq_zero.mp hz₁).resolve_left hw
  have hs (j:ℕ) (hj:j ≤ m) : (∑ i,u i*z i^j)=0:=by
    induction j with
    | zero => exact hz₀
    | succ j ih =>
      rw [rel,hv j (by omega),if_neg (show m≠j by omega),ih (by omega),mul_zero,add_zero]
  let f:=Fintype.equivFinOfCardEq hsize
  have ht:(u ∘ f.symm) ᵥ* Matrix.vandermonde (z ∘ f.symm)=0:=by
    funext j
    change (∑ i,(u ∘ f.symm) i*Matrix.vandermonde (z ∘ f.symm) i j)=0
    simp only [Matrix.vandermonde_apply,Function.comp_apply]
    exact (Equiv.sum_comp f.symm (fun i => u i*z i^j.val)).trans (hs _ (by omega))
  have hu:=Matrix.eq_zero_of_vecMul_eq_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr (hz.comp f.symm.injective)) ht
  have hu' (i:I):u i=0:=by simpa using congrFun hu (f i)
  have h:=rel m
  rw [hv m le_rfl,if_pos rfl] at h
  simp [hu'] at h

variable {d a g:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "P" => Index S 1 × (Fin a ⊕ Fin g)
local notation "Y" => MvPolynomial P ℂ
local notation "T" => Fin g × Fin (d+1)

def poleCols (x:Index S 1→ℂ) (z:ℂ) (α:Index S 1→(Fin a ⊕ Fin g)→ℂ) :
    Matrix (Index S 1) (Fin a) ℂ :=
  fun n j => α n (.inl j)*(x n-z)⁻¹

theorem pole_diag (x:Index S 1→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (V:Matrix (Index S 1) (Index S 1) ℂ)
    (hv:V*evaluation S 1 x (supportWeights S 1 (Equiv.refl _))=1)
    (z:ℂ) (hz:z≠0) (hxz:∀ n,x n≠z) (i:Fin a) :
    (V*poleCols x z (supportWeights S 1 (Equiv.refl _))) (donor d i) i ≠0 := by
  let m:=3*S (.inl i)+1
  let n : Fin (m+1)→Index S 1 := fun k => ⟨.inl i,k⟩
  let v : Fin (m+1)→ℂ:=fun k => V (donor d i) (n k)*(x (n k))⁻¹
  have hi:Function.Injective n := fun _ _ he => Fin.ext
    (congrArg (fun t:Index S 1 => t.2.val) he)
  have he (j:ℕ) (hj:j ≤ m) :
      (∑ k,v k*x (n k)^j) = if m=j then 1 else 0 := by
    let r:Fin (m+1):=⟨j,by omega⟩
    have h:=congrArg (fun M:Matrix (Index S 1) (Index S 1) ℂ => M (donor d i) (n r)) hv
    change (V*evaluation S 1 x (supportWeights S 1 (Equiv.refl _))) (donor d i) (n r) =
      (1:Matrix (Index S 1) (Index S 1) ℂ) (donor d i) (n r) at h
    rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single (.inl i),Matrix.one_apply] at h
    · rw [show donor (g:=g) d i = n (Fin.last m) by rfl] at h
      simp only [hi.eq_iff,Fin.ext_iff,Fin.val_last] at h
      simp only [v,n,r,evaluation,supportWeights,Equiv.refl_apply,if_true,one_mul,
        mul_assoc] at h ⊢
      exact h
    · intro t _ ht
      simp [evaluation,supportWeights,n,ht]
    · simp
  have hh:=rational_last (fun k => x (n k)) v m (by unfold m;omega) (hx.comp hi)
    (Fintype.card_fin _) z hz (fun k => hxz (n k)) he
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single (.inl i)]
  · simp only [v,mul_assoc,inv_mul_cancel_left₀ (hn _)] at hh
    simpa only [poleCols,supportWeights,Equiv.refl_apply,if_true,one_mul,n] using hh
  · intro t _ ht
    simp [poleCols,supportWeights,ht]
  · simp
#print axioms pole_diag
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart ProjectedOwners
  OrderedPathWitness MvPolynomial LeftRankOpen ActualSupportRank
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
variable {d a g:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "P" => Index S 1 × (Fin a ⊕ Fin g)
local notation "Y" => MvPolynomial P ℂ
local notation "T" => Fin g × Fin (d+1)

theorem pole_off (x:Index S 1→ℂ) (z:ℂ) (V:Matrix (Index S 1) (Index S 1) ℂ)
    (hv:V*evaluation S 1 x (supportWeights S 1 (Equiv.refl _))=1)
    (i j:Fin a) (h:i≠j) :
    (V*poleCols x z (supportWeights S 1 (Equiv.refl _))) (donor d i) j=0 := by
  let c : Index S 1→Bool := fun n => decide (n.1=Sum.inl i)
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro n _
  by_cases he:n.1=.inl j
  · suffices V (donor d i) n=0 by rw [this,zero_mul]
    apply inverse_preserves_blocks _ _ hv c _ _ _
    · simp [c,donor,lastIndex,he,Ne.symm h]
    · intro u v hc
      have hn:u.1≠v.1 := by
        intro h'
        exact hc (by simp only [c,h'])
      simp [evaluation,supportWeights,hn]
  · simp [poleCols,supportWeights,he]

theorem prescribed_pole (x:Index S 1→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (z:ℂ) (hz:z≠0) (hxz:∀ n,x n≠z) (N:Matrix T (Fin a) ℂ) :
    ∃ Q:Y,Q≠0 ∧ ∀ y:P→ℂ,eval y Q≠0 →
      ∃ (V:Matrix (Index S 1) (Index S 1) ℂ) (F:Reader S),
        V*evaluation S 1 x (fun n t => y (n,t))=1 ∧ Fixed S F ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=2*Fintype.card (Output S) ∧
        ∀ o i,(F*V*poleCols x z (fun n t => y (n,t))) (shortRow d a g o) i=N o i := by
  classical
  let E:Matrix (Index S 1) (Index S 1) Y:=
    fun i j => X (i,j.1)*C ((x i)⁻¹)*C ((x i)^j.2.val)
  let B:Matrix (Index S 1) (Fin a) Y:=
    fun n i => X (n,.inl i)*C ((x n-z)⁻¹)
  have ep (y:P→ℂ): E.map (eval y)=evaluation S 1 x (fun n t => y (n,t)):=by
    ext i j
    rw [Matrix.map_apply]
    simp [E,evaluation]
  have eb (y:P→ℂ): B.map (eval y)=poleCols x z (fun n t => y (n,t)):=by
    ext i j
    rw [Matrix.map_apply]
    simp [B,poleCols]
  let A:Matrix (Output S) (Index S 1) Y:=pick (rowIndex S 1)
  let L:Matrix T (Output S) Y:=pick (shortRow d a g)
  let H:Matrix (Fin a) (Index S 1) Y:=pick (donor d)
  let W:=E.adjugate*B
  let M:Matrix T (Fin a) Y:=N.map C
  let y₀:P→ℂ:=fun t => if t.1.1=t.2 then 1 else 0
  let K:=H*W
  have hL:L*L.transpose=1:=pick_cancel _ (short_inj d a g)
  obtain ⟨V₀,hV₀⟩:=support_left_inverse S 1 (Equiv.refl _) x hx hn
  have hy:(fun n t => y₀ (n,t))=supportWeights S 1 (Equiv.refl _) := by
    funext n t
    rfl
  have hE:V₀*E.map (eval y₀)=1:=by rw [ep,hy];exact hV₀
  have hd:eval y₀ E.det≠0:=by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hE
  have hW (y:P→ℂ) (V:Matrix (Index S 1) (Index S 1) ℂ) (hv:V*E.map (eval y)=1) :
      W.map (eval y)=eval y E.det • (V*poleCols x z (fun n t => y (n,t))) := by
    have hadj:E.adjugate.map (eval y)=eval y E.det • V:=by
      have hm:=(eval y).map_adjugate E
      simp only [RingHom.mapMatrix_apply] at hm
      rw [hm,RingHom.map_det,RingHom.mapMatrix_apply]
      have hEV:=mul_eq_one_comm.mp hv
      calc
        _ = (E.map (eval y)).adjugate*(E.map (eval y)*V):=by rw [hEV,Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    unfold W
    rw [Matrix.map_mul,hadj,eb,Matrix.smul_mul]
  let D:=V₀*poleCols x z (supportWeights S 1 (Equiv.refl _))
  have hk:eval y₀ K.det≠0:=by
    have he:K.map (eval y₀)=diagonal (fun i:Fin a => eval y₀ E.det * D (donor d i) i):=by
      unfold K H
      rw [Matrix.map_mul,pick_eval,pick_mul,hW y₀ V₀ hE,hy]
      ext i j
      by_cases h:i=j
      · subst j
        simp [D]
      have hem:D (donor d i) j=0:=pole_off x z V₀ hV₀ i j h
      change eval y₀ E.det * D (donor d i) j=_
      rw [hem,mul_zero,Matrix.diagonal_apply_ne _ h]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,he,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero hd (pole_diag x hx hn V₀ hV₀ z hz hxz i)
  let Fnum:=repairNumerator A L.transpose L H W M E.det
  let F₀:Reader S:=(eval y₀ K.det)⁻¹ • Fnum.map (eval y₀)
  have hf:Fnum.map (eval y₀)=eval y₀ K.det • F₀:=by
    unfold F₀
    rw [smul_smul,mul_inv_cancel₀ hk,one_smul]
  let color:Fin a ⊕ Fin g→Bool := Sum.elim (fun _ => false) (fun _ => true)
  have htri (o:Output S) (n:Index S 1) (h:color o.1=false ∨ color n.1=true) :
      F₀ o n=if rowIndex S 1 o=n then 1 else 0:=by
    have hz:(∀ t,L.transpose o t=0) ∨ (∀ b,H b n=0):=by
      rcases h with h|h
      · left
        intro t
        apply if_neg
        intro he
        rw [← he] at h
        exact Bool.noConfusion h
      · right
        intro b
        apply if_neg
        intro he
        rw [← he] at h
        exact Bool.noConfusion h
    have he:=congrArg (eval y₀) (repairNumerator_entry A L.transpose L H W M E.det o n hz)
    change eval y₀ (Fnum o n)=_ at he
    rw [map_mul] at he
    have hnum:=congrArg (fun B:Reader S => B o n) hf
    change eval y₀ (Fnum o n)=eval y₀ K.det*F₀ o n at hnum
    rw [hnum] at he
    have h':=mul_left_cancel₀ hk he
    by_cases hrow:rowIndex S 1 o=n <;> simpa [A,pick,hrow] using h'
  have hr:=free_left_stack_full_rank S x hn V₀ hV₀ color F₀ htri
  have hstack:((prescribedStackPoly E Fnum x).map (eval y₀))=
      (eval y₀ E.det*eval y₀ K.det) •
        FiniteDeformation.stack (F₀*V₀) (F₀*V₀*diagonal x):=by
    rw [eval_prescribedStackPoly E Fnum x y₀ V₀ hE,hf,
      Matrix.smul_mul (eval y₀ K.det) F₀ V₀,
      Matrix.smul_mul (eval y₀ K.det) (F₀*V₀) (diagonal x)]
    have hs:FiniteDeformation.stack (eval y₀ K.det • (F₀*V₀))
        (eval y₀ K.det • (F₀*V₀*diagonal x))=
        eval y₀ K.det • FiniteDeformation.stack (F₀*V₀) (F₀*V₀*diagonal x):=by
      ext i n
      cases i <;> rfl
    rw [hs,smul_smul]
  have hr₀:((prescribedStackPoly E Fnum x).map (eval y₀)).rank=2*Fintype.card (Output S):=by
    rw [hstack,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hd hk)),hr]
  obtain ⟨Q,hQ,hopen⟩:=exists_prescribed_rank_open E A L.transpose L H W M hL x y₀ hd hk hr₀
  refine ⟨Q,hQ,?_⟩
  intro y hy'
  obtain ⟨V,F,hv,hm,hfix,hrank⟩:=hopen y hy'
  refine ⟨V,F,?_,?_,hrank,?_⟩
  · rw [← ep];exact hv
  · apply keep_fixed
    intro o n h
    rw [hfix o n (Or.inr (fun b => if_neg (h b)))]
    by_cases hrow:rowIndex S 1 o=n <;> simp [A,pick,hrow]
  · have hdet:eval y E.det≠0:=by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
      exact Matrix.det_ne_zero_of_left_inverse hv
    unfold L at hm
    rw [pick_eval,pick_mul,hW y V hv,Matrix.mul_smul] at hm
    intro o i
    have he:=congrArg (fun B:Matrix T (Fin a) ℂ => B o i) hm
    simp only [Matrix.smul_apply,smul_eq_mul,M,Matrix.map_apply,eval_C] at he
    rw [Matrix.mul_assoc F V]
    exact mul_left_cancel₀ hdet he
#print axioms prescribed_pole
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart ProjectedOwners
  LocalParameters PartialTangent UnequalFloorWitness DenseSupportWitness BinaryDetector LocalPathWitness
  OrderedPathWitness PolynomialRightChart RegularRightChart ActualGenericCompletion ActualSupportRank
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 7200
variable {d a g b e:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

theorem pole_entry (x:Index S 1→ℂ) (hn:∀ n,x n≠0)
    (α:Index S 1→(Fin a ⊕ Fin g)→ℂ) (P:Matrix (Output S) (Index S 1) ℂ)
    (z:ℂ) (o:Output S) (j:Fin a) :
    (P*diagonal (fun n => (x n-z)⁻¹)*columns S 1 x α) o (longIn d j 0) =
      (P*poleCols x z α) o j := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [Matrix.mul_diagonal]
  change P o n*(x n-z)⁻¹*(α n (.inl j)*(x n)⁻¹*x n^1)=_
  rw [pow_one,mul_assoc (α n (.inl j)),inv_mul_cancel₀ (hn _),mul_one]
  unfold poleCols
  ring

theorem shared_left (p:ℕ) (hq:p=3*((d+1)*a+d*g)+2*(a+g))
    (hp:p=3*((d+1)*b+d*e)+(b+e)) (lam:Fin 1→ℂ) (hz:∀ i,lam i≠0)
    (M:Matrix (Fin g) (Fin a) ℂ) (u:Param T→ℂ)
    (hu:MvPolynomial.eval u (jointRegular T lam)≠0) :
    Fits (p-p) lam (fun _ => M) u := by
  classical
  have hq':Fintype.card (Index S 1)=p:=by
    simp only [index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp':Fintype.card (Index T 0)=p:=by
    simp only [index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,Nat.add_zero,one_mul]
    exact hp.symm
  obtain ⟨hreg,hpol⟩:=(joint_iff T lam u).mp hu
  obtain ⟨hn,hy,_⟩:=(regular_iff T u).mp hreg
  have hd:=fun i => ((regularPole_iff T u (lam i)).mp (hpol i)).2
  rw [Nat.sub_self]
  let f:Nodes T ≃ Index S 1:= Fintype.equivOfCardEq (hp'.trans hq'.symm)
  let idx:Nodes T ⊕ Fin 0 ≃ Index S 1:=(Equiv.sumEmpty _ _).trans f
  let x:=node T u ∘ f.symm
  have hx:Function.Injective x:=hy.comp f.symm.injective
  have hnx:∀ n,x n≠0:=fun n => hn _
  have hxz:∀ i n,x n≠lam i:=fun i n => hd i _
  let N:Matrix (Fin g × Fin (d+1)) (Fin a) ℂ :=
    fun t i => if t.2.val=d then M t.1 i else 0
  obtain ⟨Q,hQ,hopen⟩:=prescribed_pole x hx hnx (lam 0) (hz 0) (hxz 0) N
  refine ⟨idx,x,fun i n => (x n-lam i)⁻¹,hx,hnx,?_,?_,Q,hQ,?_⟩
  · intro o
    change node T u (f.symm (f o))=_
    rw [f.symm_apply_apply]
  · exact fun i => ⟨1,fun n => inv_mul_cancel₀ (sub_ne_zero.mpr (hxz i n))⟩
  intro y hyv
  obtain ⟨V,F,hv,hf,hr,he⟩:=hopen y hyv
  refine ⟨fun n t => y (n,t),V,F,fun _ _ => rfl,hv,hf,hr,?_⟩
  intro i
  rw [Subsingleton.elim i 0]
  ext o j
  have h (l:Fin (d+1)) : (F*V*poleCols x (lam 0) (fun n t => y (n,t))) (shortOut d o l) j=
      if l.val=d then M o j else 0:=he (o,l) j
  rw [leftFactor,Finset.sum_eq_single 0]
  · rw [pole_entry x hnx,h]
    simp
  · intro l _ hl
    have h₁:l.val≠0:=fun hu => hl (Fin.ext hu)
    have he':d-l.val≠d:=by omega
    rw [pole_entry x hnx,h]
    simp [he']
  · simp
#print axioms shared_left
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 8200
variable {d a g b e r s:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def bridge (f:Fin r→Fin g) (h:Fin r→Fin a) : Matrix (Fin g) (Fin a) ℂ :=
  (pick f:Matrix _ _ ℂ).transpose * (pick h:Matrix (Fin r) (Fin a) ℂ)

theorem bridge_row (f:Fin r→Fin g) (h:Fin r→Fin a) (hf:Function.Injective f)
    (i:Fin r) (j:Fin a) : bridge f h (f i) j=if h i=j then 1 else 0 := by
  have he: (pick f:Matrix _ _ ℂ) * bridge f h = pick h:=by
    erw [bridge,← Matrix.mul_assoc,pick_cancel _ hf,Matrix.one_mul]
  rw [pick_mul] at he
  exact congrArg (fun B:Matrix _ _ ℂ => B i j) he

theorem singleton_eval (f:Fin r→Fin g) (h:Fin r→Fin a) (hf:Function.Injective f)
    (t:Fin s→Fin b) (l:Fin s→Fin e) (ht:Function.Injective t)
    (lam:Fin 1→ℂ) (u:Param T→ℂ) (c:Fin e→ℂ) (W:Fin b→ℂ)
    (hr:∀ k j,rightFactor (lam 0) (actualPoleMoment T u (lam 0)) k j =
      bridge t l j k*c k/W j)
    (Z:Matrix (Fin a) (Fin e) ℂ) (i:Fin r) (j:Fin s) :
    response lam (fun _ => bridge f h) u Z (f i,t j)=
      Z (h i) (l j)*(c (l j)/W (t j)) := by
  change (∑ v:Fin 1,(bridge f h * Z * rightFactor (lam v) (actualPoleMoment T u (lam v))) (f i) (t j))=_
  rw [Fin.sum_univ_one,Matrix.mul_apply,Finset.sum_eq_single (l j)]
  · rw [hr,bridge_row t l ht,if_pos rfl,one_mul,Matrix.mul_apply]
    simp [bridge_row f h hf]
  · intro k _ hk
    rw [hr,bridge_row t l ht,if_neg (Ne.symm hk),zero_mul,zero_div,mul_zero]
  · simp

theorem singleton_rank (f:Fin r→Fin g) (h:Fin r→Fin a) (hf:Function.Injective f)
    (hh:Function.Injective h) (t:Fin s→Fin b) (l:Fin s→Fin e)
    (ht:Function.Injective t) (hl:Function.Injective l)
    (lam:Fin 1→ℂ) (u:Param T→ℂ) (c:Fin e→ℂ) (W:Fin b→ℂ)
    (hc:∀ k,c k≠0) (hw:∀ j,W j≠0)
    (hr:∀ k j,rightFactor (lam 0) (actualPoleMoment T u (lam 0)) k j =
      bridge t l j k*c k/W j) :
    r*s≤Module.finrank ℂ (LinearMap.range (response lam (fun _ => bridge f h) u)) := by
  let A:=response lam (fun _ => bridge f h) u
  let P:LinearMap.range A →ₗ[ℂ] (Fin r × Fin s → ℂ):=
    { toFun:=fun y i => y.val (f i.1,t i.2)
      map_add':=fun _ _ => rfl
      map_smul':=fun _ _ => rfl }
  have hs:Function.Surjective P:=by
    intro w
    let X:Matrix (Fin r) (Fin s) ℂ:=fun i j => w (i,j)/(c (l j)/W (t j))
    let Z:Matrix (Fin a) (Fin e) ℂ:=(pick h:Matrix _ _ ℂ).transpose * X * (pick l:Matrix (Fin s) (Fin e) ℂ)
    have he:(pick h:Matrix _ _ ℂ) * Z * (pick l:Matrix _ _ ℂ).transpose=X:=by
      unfold Z
      erw [← Matrix.mul_assoc,← Matrix.mul_assoc,pick_cancel _ hh,Matrix.one_mul,
        Matrix.mul_assoc,pick_cancel _ hl,Matrix.mul_one]
    have hs' (i:Fin r) (j:Fin s):Z (h i) (l j)=X i j:=by
      rw [pick_mul] at he
      have h₀:=congrArg (fun B:Matrix _ _ ℂ => B i j) he
      simpa [Matrix.mul_apply,pick] using h₀
    refine ⟨⟨A Z,Z,rfl⟩,?_⟩
    funext p
    rcases p with ⟨i,j⟩
    change response lam (fun _ => bridge f h) u Z (f i,t j)=_
    rw [singleton_eval f h hf t l ht lam u c W hr,hs']
    exact div_mul_cancel₀ _ (div_ne_zero (hc _) (hw _))
  have hP:=LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hP
  exact hP
#print axioms singleton_rank
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 7200

theorem singleton_chart (d a g b e p:ℕ)
    (hq:p=3*((d+1)*a+d*g)+2*(a+g))
    (hp:p=3*((d+1)*b+d*e)+(b+e))
    (ht:a*e ≤ min a g * min e b + p) : Chart d a g b e p p := by
  let T:=OrderedPathWitness.balanced d b e
  let f:=Fin.castLE (min_le_right a g)
  let h:=Fin.castLE (min_le_left a g)
  let t:=Fin.castLE (min_le_right e b)
  let l:=Fin.castLE (min_le_left e b)
  obtain ⟨x,hx,hn'⟩:=disjoint_values (I:=Nodes T) {0} (Set.finite_singleton _)
  have hn:∀ n,x n≠0:=fun n => hn' n
  obtain ⟨lam,_,hz,havoid,hl⟩:=endpoint x hx hn 1
  obtain ⟨u,c,hu,hc,hr⟩:=realize_right x hx hn lam hz havoid hl (bridge t l)
  have hw (j:Fin b):(highPoly x j).eval (lam 0)≠0:=by
    apply Lagrange.eval_nodal_not_at_node
    intro i _ he
    exact havoid 0 (highSite d j i) he.symm
  apply chart_of_factors
  refine ⟨1,lam,fun _ => bridge f h,fun u hu => shared_left p hq hp lam hz _ u hu,
    u,hu,ht.trans (Nat.add_le_add_right ?_ p)⟩
  exact singleton_rank f h (Fin.castLE_injective _) (Fin.castLE_injective _) t l
    (Fin.castLE_injective _) (Fin.castLE_injective _) lam u (c 0)
    (fun j => (highPoly x j).eval (lam 0)) (hc 0) hw (hr 0)

/-- After the one-pole bound only two opposite orderings survive.
The slack p is the number of shared labels. -/
def Opposite : Prop := ∀ d a g B D p:ℕ, 0<d → 0<g → 3*a<4*g →
  p=3*((d+1)*a+d*g)+2*(a+g) → p=3*((d+1)*B+d*D)+(B+D) →
  0<a → 0<B → 0<D → a*D≤g*B+p →
  ((a<g ∧ B<D ∧ a*B+p<a*D) ∨ (g<a ∧ D<B ∧ g*D+p<a*D)) →
  Chart d a g B D p p

theorem shared_of_opposite (h:Opposite) : Shared := by
  intro d a g B D p hd hg hr hq hp ha _ hb he _ hcap _
  by_cases ht:a*D ≤ min a g * min D B+p
  · exact singleton_chart d a g B D p hq hp ht
  apply h d a g B D p hd hg hr hq hp ha hb he hcap
  rcases le_total a g with hag|hag <;> rcases le_total D B with hdb|hdb
  · rw [min_eq_left hag,min_eq_left hdb] at ht
    omega
  · rw [min_eq_left hag,min_eq_right hdb] at ht
    left
    refine ⟨lt_of_le_of_ne hag ?_,lt_of_le_of_ne hdb ?_,by omega⟩
    · intro heq
      rw [heq] at ht hcap
      exact ht hcap
    · intro heq
      rw [heq] at ht
      omega
  · rw [min_eq_right hag,min_eq_left hdb] at ht
    right
    refine ⟨lt_of_le_of_ne hag ?_,lt_of_le_of_ne hdb ?_,by omega⟩
    · intro heq
      rw [heq] at ht
      omega
    · intro heq
      rw [heq] at ht hcap
      exact ht hcap
  · rw [min_eq_right hag,min_eq_right hdb] at ht
    exact (ht hcap).elim

theorem rect_from_opposite (h:Opposite) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 :=
  rect_from_shared_only (shared_of_opposite h)
#print axioms singleton_chart
#print axioms shared_of_opposite
#print axioms rect_from_opposite
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! Section 3, before passage to actual nodes.  Use both orientations of
the Fourier matrix.  The number of powers is controlled by the number
of free terminal coefficients, not by the width of the right block. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix FourierMatching
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 7400
variable {a g b e m:ℕ}

def lowSeries (C:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (x:Fin e→ℂ) :
    Matrix (Fin g × Fin b) (Fin a × Fin e) ℂ :=
  fun u v => ∑ k,C k u.1 v.1 * (R u.2 v.2 * x v.2 ^ k.val)

def highSeries (C:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (x:Fin b→ℂ) :
    Matrix (Fin g × Fin b) (Fin a × Fin e) ℂ :=
  fun u v => ∑ k,C k u.1 v.1 * (R u.2 v.2 * x u.2 ^ k.val)

theorem low_series_rank (ha:0<a) (hb:0<b) (hag:a≤g) (hbe:b≤e) (hm:g ≤ m*a) :
    ∃ (C:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ)
      (x:Fin e→ℂ), Function.Injective x ∧ (∀ i,x i≠0) ∧
      (lowSeries C R x).rank=min (a*e) (g*b) := by
  have hgate : (b*g ≤ e*a ∧ (g:ℤ) - (Int.gcd (g:ℤ) (a:ℤ) : ℤ) ≤ (m:ℤ)*a) ∨
      (e*a ≤ b*g ∧ (e:ℤ) - (Int.gcd (e:ℤ) (b:ℤ) : ℤ) ≤ (m:ℤ)*b) := by
    rcases le_total (b*g) (e*a) with hl|hl
    · left
      refine ⟨hl,?_⟩
      have hh:(g:ℤ)≤(m:ℤ)*a:=by exact_mod_cast hm
      omega
    · right
      refine ⟨hl,?_⟩
      have ht:e ≤ m*b:=by
        apply le_of_mul_le_mul_right _ ha
        exact hl.trans ((Nat.mul_le_mul_left b hm).trans_eq (by ring))
      have hh:(e:ℤ)≤(m:ℤ)*b:=by exact_mod_cast ht
      omega
  obtain ⟨x,y,v,E,H,hx,_,hx',_,_,_,_,_,hr⟩:=full_rank hb hbe ha hag hgate
  let C:Fin (m+1)→Matrix (Fin g) (Fin a) ℂ:=fun k i j => y i ^ (H j).val * v i k.val
  let R:Matrix (Fin b) (Fin e) ℂ:=fun j l => x l ^ (E j).val
  refine ⟨C,R,x,hx,?_,?_⟩
  · intro i hi
    have h:=hx' i
    rw [hi,zero_pow (show e≠0 by omega)] at h
    exact zero_ne_one h
  have he:lowSeries C R x=(K x y m v E H).transpose.submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _):=by
    ext u w
    change (∑ k:Fin (m+1),C k u.1 w.1*(R u.2 w.2*x w.2^k.val))=
      x w.2^(E u.2).val*y u.1^(H w.1).val*poly (v u.1) m (x w.2)
    rw [poly,← Fin.sum_univ_eq_sum_range (fun k => v u.1 k*x w.2^k) (m+1),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [C,R]
    ring
  rw [he,Matrix.rank_submatrix,Matrix.rank_transpose,hr,Nat.mul_comm b g,Nat.mul_comm e a,min_comm]

theorem high_series_rank (hg:0<g) (he:0<e) (hga:g≤a) (heb:e≤b) (h:3*a<4*g) :
    ∃ (C:Fin (2+1)→Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ)
      (x:Fin b→ℂ), Function.Injective x ∧ (∀ i,x i≠0) ∧
      (highSeries C R x).rank=min (a*e) (g*b) := by
  have hgate : (e*a ≤ b*g ∧ (a:ℤ) - (Int.gcd (a:ℤ) (g:ℤ) : ℤ) ≤ ((2:ℕ):ℤ)*g) ∨
      (b*g ≤ e*a ∧ (b:ℤ) - (Int.gcd (b:ℤ) (e:ℤ) : ℤ) ≤ ((2:ℕ):ℤ)*e) := by
    rcases le_total (e*a) (b*g) with hl|hl
    · exact .inl ⟨hl,by omega⟩
    · refine .inr ⟨hl,?_⟩
      have ht:b≤2*e:=by
        apply le_of_mul_le_mul_right _ hg
        exact hl.trans ((Nat.mul_le_mul_left e (show a≤2*g by omega)).trans_eq (by ring))
      omega
  obtain ⟨x,y,v,E,H,hx,_,hx',_,_,_,_,_,hr⟩:=full_rank he heb hg hga hgate
  let C:Fin (2+1)→Matrix (Fin g) (Fin a) ℂ:=fun k i j => y j ^ (H i).val * v j k.val
  let R:Matrix (Fin b) (Fin e) ℂ:=fun j l => x j ^ (E l).val
  refine ⟨C,R,x,hx,?_,?_⟩
  · intro i hi
    have h':=hx' i
    rw [hi,zero_pow (show b≠0 by omega)] at h'
    exact zero_ne_one h'
  have hxK:highSeries C R x=(K x y 2 v E H).submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _):=by
    ext u w
    change (∑ k:Fin (2+1),C k u.1 w.1*(R u.2 w.2*x u.2^k.val))=
      x u.2^(E w.2).val*y w.1^(H u.1).val*poly (v w.1) 2 (x u.2)
    rw [eval_two,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [C,R]
    ring
  rw [hxK,Matrix.rank_submatrix,hr,Nat.mul_comm e a,Nat.mul_comm b g]

theorem power_budget (d:ℕ) (hd:0<d) (ha:0<a) (hag:a≤g) :
    ∃ m:ℕ, g ≤ m*a ∧ (m+1)*a≤(d+1)*(a+g) := by
  let m:=(g+a-1)/a
  have he:m*a+(g+a-1)%a=g+a-1:=Nat.div_add_mod' _ _
  have hh:=Nat.mod_lt (g+a-1) ha
  refine ⟨m,by omega,?_⟩
  rw [Nat.add_mul,one_mul]
  have hu:=Nat.mul_le_mul_right (a+g) (show 2≤d+1 by omega)
  omega

#print axioms low_series_rank
#print axioms high_series_rank
#print axioms power_budget
end
end ResearchVerification.Friedland.RectH2.CommonFloor
