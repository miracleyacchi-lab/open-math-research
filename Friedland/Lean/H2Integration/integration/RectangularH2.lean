import StructuredResponse


/-! The normalized high and low terminal coefficients for arbitrary group
lengths. The mixing weights depend on the nodes, not on the pole. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Polynomial TriangularPoleInterpolation
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 7100
variable {m n:ℕ}

theorem arbitrary_top (hm:0 < m) (x:Fin (m+1)→ℂ) (hx:Function.Injective x)
    (lam:ℂ) (hl:∀ i,x i≠lam) :
    (poleInterpolant x lam).coeff m= -(lam/(Lagrange.nodal Finset.univ x).eval lam) := by
  let f:=Lagrange.nodal Finset.univ x
  let P:=poleInterpolant x lam
  have hfd:f.natDegree=m+1:=by simp [f]
  have htop:f.coeff (m+1)=1:=by
    rw [← hfd]
    change f.leadingCoeff=1
    exact Lagrange.nodal_monic
  have hPd:P.natDegree ≤ m:=pole_degree x hx lam
  have hp:P.coeff (m+1)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have H:=congrArg (fun q:ℂ[X] => q.coeff (m+1))
    (pole_identity (Nat.succ_pos m) x hx lam hl)
  change ((X-C lam)*P).coeff (m+1)=(X-C (lam/f.eval lam)*f).coeff (m+1) at H
  rw [sub_mul,coeff_sub,coeff_X_mul P m,coeff_C_mul,hp,mul_zero,sub_zero,
    coeff_sub,coeff_C_mul,htop,mul_one] at H
  have hX:(X:ℂ[X]).coeff (m+1)=0:=coeff_eq_zero_of_natDegree_lt (by
    rw [natDegree_X]
    omega)
  rw [hX,zero_sub] at H
  exact H

def terminalCoeff (z:Fin (n+1)→ℂ) (i:Fin (n+1)) :=
  (Lagrange.basis Finset.univ z i).coeff n

theorem terminal_nonzero (z:Fin (n+1)→ℂ) (hz:Function.Injective z) (i:Fin (n+1)) :
    terminalCoeff z i≠0 := by
  have h:(Lagrange.basis Finset.univ z i).natDegree=n:=by
    rw [Lagrange.natDegree_basis hz.injOn (Finset.mem_univ i)]
    simp
  have hb:=leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero hz.injOn (Finset.mem_univ i))
  unfold leadingCoeff at hb
  rw [h] at hb
  exact hb

def betaWeight (x:Fin (m+1)→ℂ) (z:Fin (n+1)→ℂ) (c:Fin (n+1)→ℂ) (i:Fin (n+1)) :=
  -c i/(terminalCoeff z i*(Lagrange.nodal Finset.univ x).eval (z i))

def lowResidual (x:Fin (m+1)→ℂ) (z:Fin (n+1)→ℂ) (β:Fin (n+1)→ℂ) (lam:ℂ) :=
  Lagrange.interpolate Finset.univ z (fun i => β i*
    (z i/(z i-lam)-(poleInterpolant x lam).eval (z i)))

theorem low_terminal (hm:0 < m) (x:Fin (m+1)→ℂ) (hx:Function.Injective x)
    (z:Fin (n+1)→ℂ) (hz:Function.Injective z) (hd:∀ i j,x i≠z j)
    (c:Fin (n+1)→ℂ) (lam:ℂ) (hl:∀ i,x i≠lam) (hn:∀ j,z j≠lam) :
    (lowResidual x z (betaWeight x z c) lam).coeff n =
      (poleInterpolant x lam).coeff m * ∑ i,c i*(z i-lam)⁻¹ := by
  rw [lowResidual,Lagrange.interpolate_apply,finsetSum_coeff,arbitrary_top hm x hx lam hl,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let f:=Lagrange.nodal Finset.univ x
  have hf:f.eval (z i)≠0:=Lagrange.eval_nodal_not_at_node (fun j _ => (hd j i).symm)
  have hh:f.eval lam≠0:=Lagrange.eval_nodal_not_at_node (fun j _ => (hl j).symm)
  have hu:z i/(z i-lam)-(poleInterpolant x lam).eval (z i)=
      lam*f.eval (z i)/((z i-lam)*f.eval lam):=
    pole_residual (Nat.succ_pos m) x hx lam (z i) hl (hn i)
  rw [coeff_C_mul,hu]
  change -c i/(terminalCoeff z i*f.eval (z i))*(lam*f.eval (z i)/((z i-lam)*f.eval lam))*
    terminalCoeff z i= -(lam/f.eval lam)*(c i*(z i-lam)⁻¹)
  field_simp [terminal_nonzero z hz i,hf,hh,sub_ne_zero.mpr (hn i)]

#print axioms arbitrary_top
#print axioms terminal_nonzero
#print axioms low_terminal
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Left interpolation on the actual sigma index of the evaluation
matrix. A low node may have a high weight in every high column. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments TriangularPoleInterpolation
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000
variable {a g:ℕ}
local notation "G" => Fin a ⊕ Fin g
variable (s:Fin a ⊕ Fin g → ℕ)
local notation "N" => Index s 1

def triangularAlpha (β:∀ l:Fin g,Fin (3*s (.inr l)+1+1) → Fin a → ℂ) (r:N) (h:G) : ℂ :=
  match r,h with
  | ⟨.inl j,_⟩,.inl i => if j=i then 1 else 0
  | ⟨.inl _,_⟩,.inr _ => 0
  | ⟨.inr l,t⟩,.inl i => β l t i
  | ⟨.inr l,_⟩,.inr l' => if l=l' then 1 else 0

def groupAction (v:N→ℂ) (h:G) (z:ℂ) :=
  ∑ t:Fin (3*s h+1+1),z^t.val*v ⟨h,t⟩

theorem triangular_action (x:N→ℂ) (β:∀ l:Fin g,Fin (3*s (.inr l)+1+1) → Fin a → ℂ) (v:N→ℂ) (i:N) :
    (evaluation s 1 x (triangularAlpha s β) *ᵥ v) i =
      (x i)⁻¹*(∑ j:Fin a,triangularAlpha s β i (.inl j)*groupAction s v (.inl j) (x i)+
        ∑ l:Fin g,triangularAlpha s β i (.inr l)*groupAction s v (.inr l) (x i)) := by
  rw [mulVec,dotProduct,Fintype.sum_sigma,Fintype.sum_sum_type,mul_add]
  simp only [Finset.mul_sum,groupAction,evaluation]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem action_high (x:N→ℂ) (β:∀ l:Fin g,Fin (3*s (.inr l)+1+1) → Fin a → ℂ) (v:N→ℂ) (i:Fin a) (k:Fin (3*s (.inl i)+1+1)) :
    (evaluation s 1 x (triangularAlpha s β) *ᵥ v) ⟨.inl i,k⟩ =
      (x ⟨.inl i,k⟩)⁻¹*groupAction s v (.inl i) (x ⟨.inl i,k⟩) := by
  rw [triangular_action]
  simp [triangularAlpha,ite_mul]

theorem action_low (x:N→ℂ) (β:∀ l:Fin g,Fin (3*s (.inr l)+1+1) → Fin a → ℂ) (v:N→ℂ) (l:Fin g) (k:Fin (3*s (.inr l)+1+1)) :
    (evaluation s 1 x (triangularAlpha s β) *ᵥ v) ⟨.inr l,k⟩ =
      (x ⟨.inr l,k⟩)⁻¹*((∑ j,β l k j*groupAction s v (.inl j) (x ⟨.inr l,k⟩))+
        groupAction s v (.inr l) (x ⟨.inr l,k⟩)) := by
  rw [triangular_action]
  simp [triangularAlpha,ite_mul]

def ownerNodes (x:N→ℂ) (h:G) (j:Fin (3*s h+1+1)) := x ⟨h,j⟩
theorem owner_inj (x:N→ℂ) (hx:Function.Injective x) (h:G) :
    Function.Injective (ownerNodes s x h) := by
  intro i j he
  exact Fin.ext (congrArg (fun n:N => n.2.val) (hx he))

theorem triangular_left (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0) (β:∀ l:Fin g,Fin (3*s (.inr l)+1+1) → Fin a → ℂ) :
    ∃ V:Matrix N N ℂ,V*evaluation s 1 x (triangularAlpha s β)=1 := by
  classical
  let E:=evaluation s 1 x (triangularAlpha s β)
  have hi:Function.Injective E.mulVec:=by
    apply FiniteDeformation.injective_of_zero
    intro v hv
    have hh (i:Fin a):(fun t => v ⟨.inl i,t⟩)=0:=by
      apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (owner_inj s x hx (.inl i))
      intro k
      have hu:=congrFun hv ⟨.inl i,k⟩
      unfold E at hu
      rw [action_high] at hu
      exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero (hn _))
    have he (i:Fin a) (z:ℂ):groupAction s v (.inl i) z=0:=by
      apply Finset.sum_eq_zero
      intro k _
      exact mul_eq_zero_of_right _ (congrFun (hh i) k)
    have hl (l:Fin g):(fun t => v ⟨.inr l,t⟩)=0:=by
      apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (owner_inj s x hx (.inr l))
      intro k
      have hu:=congrFun hv ⟨.inr l,k⟩
      unfold E at hu
      rw [action_low] at hu
      simp only [he,mul_zero,Finset.sum_const_zero,zero_add] at hu
      exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero (hn _))
    funext n
    rcases n with ⟨i|l,t⟩
    · exact congrFun (hh i) t
    · exact congrFun (hl l) t
  obtain ⟨B,hB⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (FiniteDeformation.transpose_surjective E hi)
  refine ⟨B.transpose,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
    using congrArg (fun A:Matrix N N ℂ => A.transpose) hB

#print axioms action_low
#print axioms triangular_left
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments TriangularPoleInterpolation LeftStackedRank OrderedPathWitness
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
variable {d a g:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "N" => Index S 1

theorem residual_degree {m n:ℕ} (x:Fin (m+1)→ℂ)
    (z:Fin (n+1)→ℂ) (hz:Function.Injective z) (β:Fin (n+1)→ℂ) (lam:ℂ) :
    (lowResidual x z β lam).natDegree≤n := by
  let P:=lowResidual x z β lam
  by_cases h:P=0
  · change P.natDegree≤_
    simp [h]
  apply Nat.le_of_lt_succ
  apply (Polynomial.natDegree_lt_iff_degree_lt h).mpr
  unfold P lowResidual
  simpa only [Finset.card_univ,Fintype.card_fin] using
    (Lagrange.degree_interpolate_lt (s:=Finset.univ)
      (fun i => β i*(z i/(z i-lam)-(poleInterpolant x lam).eval (z i))) hz.injOn)

def columnPoly (x:N→ℂ) (β:∀ l:Fin g,Fin (3*S (.inr l)+1+1) → Fin a → ℂ) (w:ℂ) (i:Fin a) :
    Fin a ⊕ Fin g → Polynomial ℂ
  | .inl j => if j=i then poleInterpolant (ownerNodes S x (.inl i)) w else 0
  | .inr l => lowResidual (ownerNodes S x (.inl i)) (ownerNodes S x (.inr l))
      (fun k => β l k i) w

theorem column_coefficients (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (β:∀ l:Fin g,Fin (3*S (.inr l)+1+1) → Fin a → ℂ) (V:Matrix N N ℂ) (hv:V*evaluation S 1 x (triangularAlpha S β)=1)
    (w:ℂ) (i:Fin a) (n:N) :
    (V*poleCols x w (triangularAlpha S β)) n i =
      (columnPoly x β w i n.1).coeff n.2.val := by
  let P:=columnPoly x β w i
  let v:=fun n:N => (P n.1).coeff n.2.val
  have hd (h:Fin a ⊕ Fin g):(P h).natDegree+1≤3*S h+1+1:=by
    cases h with
    | inl j =>
      by_cases he:j=i
      · subst j
        apply Nat.succ_le_succ
        simpa [P,columnPoly] using (pole_degree _ (owner_inj S x hx (.inl i)) w)
      · simp [P,columnPoly,he]
    | inr l =>
      exact Nat.succ_le_succ (residual_degree _ _ (owner_inj S x hx (.inr l)) _ _)
  have he (h:Fin a ⊕ Fin g) (z:ℂ):groupAction S v h z=(P h).eval z:=by
    rw [← eval_fin_le _ _ (hd h) z]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  let rhs:=fun n:N => triangularAlpha S β n (.inl i)*(x n-w)⁻¹
  have hr:evaluation S 1 x (triangularAlpha S β) *ᵥ v=rhs:=by
    funext u
    rcases u with ⟨j|l,k⟩
    · rw [action_high,he]
      by_cases hij:j=i
      · subst j
        have hh:=pole_at_node _ (owner_inj S x hx (.inl i)) w k
        simp only [P,columnPoly,ite_true,rhs,triangularAlpha,one_mul]
        unfold ownerNodes at hh ⊢
        rw [hh]
        rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (hn _),one_mul]
      · simp [P,columnPoly,rhs,triangularAlpha,hij]
    · rw [action_low,he]
      simp_rw [he]
      rw [Finset.sum_eq_single i]
      · let z:=ownerNodes S x (.inr l)
        let t:=ownerNodes S x (.inl i)
        have hL:(P (.inr l)).eval (z k)=β l k i*(z k/(z k-w)-(poleInterpolant t w).eval (z k)) :=
          Lagrange.eval_interpolate_at_node _ (owner_inj S x hx (.inr l)).injOn (Finset.mem_univ k)
        change (z k)⁻¹*(β l k i*(P (.inl i)).eval (z k)+(P (.inr l)).eval (z k))=
          β l k i*(z k-w)⁻¹
        rw [hL,show P (.inl i)=poleInterpolant t w by simp [P,columnPoly,t]]
        have hz:z k≠0:=hn _
        rw [mul_sub,add_comm (_ * (poleInterpolant t w).eval _) _,sub_add_cancel,div_eq_mul_inv]
        calc
          _ = (z k)⁻¹*z k*(β l k i*(z k-w)⁻¹) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hz,one_mul]
      · intro j _ hji
        simp [P,columnPoly,hji]
      · simp
  have hsol:V *ᵥ rhs=v:=by rw [← hr,Matrix.mulVec_mulVec,hv,Matrix.one_mulVec]
  exact congrFun hsol n

#print axioms residual_degree
#print axioms column_coefficients
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments TriangularPoleInterpolation LeftStackedRank OrderedPathWitness
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800
variable {d a g:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "N" => Index S 1

def mixAlpha (x:N→ℂ) (c:∀ l:Fin g,Fin (3*S (.inr l)+1+1) → Fin a → ℂ) : (∀ l:Fin g,Fin (3*S (.inr l)+1+1) → Fin a → ℂ) :=
  fun l t i => betaWeight (ownerNodes S x (.inl i)) (ownerNodes S x (.inr l))
    (fun j => c l j i) t

def highScale (x:N→ℂ) (w:ℂ) (i:Fin a) :=
  -(w/(Lagrange.nodal Finset.univ (ownerNodes S x (.inl i))).eval w)

theorem terminal_table (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (c:∀ l:Fin g,Fin (3*S (.inr l)+1+1) → Fin a → ℂ) :
    let α:=triangularAlpha S (mixAlpha x c)
    ∃ V:Matrix N N ℂ,V*evaluation S 1 x α=1 ∧
      ∀ w:ℂ,w≠0 → (∀ n,x n≠w) → ∀ i:Fin a,
        highScale x w i≠0 ∧
        (∀ j:Fin a,(V*poleCols x w α) (lastIndex S (.inl j)) i =
          if j=i then highScale x w i else 0) ∧
        ∀ l:Fin g,(V*poleCols x w α) (lastIndex S (.inr l)) i =
          highScale x w i * ∑ t,c l t i*(x ⟨.inr l,t⟩-w)⁻¹ := by
  let β:=mixAlpha x c
  obtain ⟨V,hv⟩:=triangular_left S x hx hn β
  refine ⟨V,hv,?_⟩
  intro w hw he i
  let X:=ownerNodes S x (.inl i)
  have hi:Function.Injective X:=owner_inj S x hx (.inl i)
  have hh:∀ j,X j≠w:=fun j => he _
  have hp:0<3*S (.inl i)+1:=Nat.succ_pos _
  have ht:(poleInterpolant X w).coeff (3*S (.inl i)+1)=highScale x w i:=
    arbitrary_top hp X hi w hh
  refine ⟨neg_ne_zero.mpr (div_ne_zero hw (Lagrange.eval_nodal_not_at_node
    (fun j _ => (hh j).symm))),?_,?_⟩
  · intro j
    rw [column_coefficients x hx hn β V hv w i]
    by_cases hj:j=i
    · subst j
      rw [if_pos rfl]
      change (columnPoly x β w i (.inl i)).coeff (3*S (.inl i)+1)=_
      rw [columnPoly,if_pos rfl]
      exact ht
    · rw [if_neg hj]
      change (columnPoly x β w i (.inl j)).coeff (3*S (.inl j)+1)=_
      rw [columnPoly,if_neg hj,Polynomial.coeff_zero]
  · intro l
    rw [column_coefficients x hx hn β V hv w i]
    let Z:=ownerNodes S x (.inr l)
    have hz:Function.Injective Z:=owner_inj S x hx (.inr l)
    have hd:∀ j k,X j≠Z k:=by
      intro j k h
      have e:(⟨.inl i,j⟩:N)=⟨.inr l,k⟩:=hx h
      have h₁ := congrArg (fun n:N => n.1) e
      cases h₁
    have h:=low_terminal hp X hi Z hz hd (fun t => c l t i) w hh (fun _ => he _)
    rw [ht] at h
    exact h

#print axioms terminal_table
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! All terminal columns are free. The output reader is simultaneously
chosen for the whole family of poles. Its prescribed columns are fixed
by construction. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments EvaluationChart LeftStackedRank ProjectedOwners
  LocalParameters PartialTangent UnequalFloorWitness DenseSupportWitness BinaryDetector LocalPathWitness
  OrderedPathWitness PolynomialRightChart RegularRightChart ActualGenericCompletion ActualSupportRank
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8200
variable {d a g w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "G" => Fin a ⊕ Fin g
local notation "N" => Index S 1
local notation "T" => Fin g × Fin (d+1)
local notation "U" => Fin (d+1) × (Fin a ⊕ Fin g)

def extended (B:Matrix T G ℂ) : Reader S :=
  pick (rowIndex S 1)+(pick (shortRow d a g) : Matrix T (Output S) ℂ).transpose*B*(pick (lastIndex S) : Matrix G N ℂ)

theorem extended_fixed (B:Matrix T G ℂ) : Fixed S (extended B) := by
  have he (o:Output S) (n:N) (h:∀ i,lastIndex S i≠n) :
      extended B o n=pick (rowIndex S 1) o n:=by
    simp [extended,Matrix.mul_apply,pick,h]
  have hr (o t:Output S):extended B o (rowIndex S 1 t)=if o=t then 1 else 0:=by
    rw [he,pick]
    · simp only [(row_injective S 1).eq_iff]
    · intro i h
      have h':3*S i+1=3*t.2.val:=congrArg (fun n:N => n.2.val) h
      omega
  refine ⟨?_,?_,fun o i => hr o (low S i),fun o i => hr o (high S i)⟩
  · intro o t
    rw [he,pick,if_neg (row_ne_col S 1 o t)]
    intro i h
    have h':3*S i+1=3*t.2.val+1:=congrArg (fun n:N => n.2.val) h
    have hg:i=t.1:=congrArg Sigma.fst h
    rw [hg] at h'
    have := t.2.isLt
    omega
  · intro o t
    rw [he,pick,if_neg (row_ne_one S 1 o t)]
    intro i h
    have h':3*S i+1=3*t.2.val+2:=congrArg (fun n:N => n.2.val) h
    omega

theorem extended_action (B:Matrix T G ℂ) (D:Matrix N (Fin a) ℂ) (o:Fin g)
    (t:Fin (d+1)) (j:Fin a) :
    (extended B*D) (shortOut d o t) j =
      D (rowIndex S 1 (shortOut d o t)) j+
        ∑ h,B (o,t) h*D (lastIndex S h) j := by
  let R:Matrix T (Output S) ℂ:=pick (shortRow d a g)
  have he:R*(extended B*D)=R*((pick (rowIndex S 1) : Reader S)*D)+B*((pick (lastIndex S) : Matrix G N ℂ)*D):=by
    unfold extended
    rw [Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc R,
      ← Matrix.mul_assoc R,← Matrix.mul_assoc R,← Matrix.mul_assoc R,
      show R*(pick (shortRow d a g) : Matrix T (Output S) ℂ).transpose=1 from pick_cancel _ (short_inj d a g),
      Matrix.one_mul,Matrix.mul_assoc R,Matrix.mul_assoc B]
  unfold R at he
  rw [pick_mul,pick_mul (shortRow d a g),pick_mul,pick_mul] at he
  have hv:=congrArg (fun C:Matrix T (Fin a) ℂ => C (o,t) j) he
  rw [Matrix.add_apply,Matrix.mul_apply] at hv
  exact hv

def samples (lam:Fin w→ℂ) (D:Fin w→Matrix N (Fin a) ℂ) :
    Matrix U (Fin w × Fin a) ℂ := fun r p =>
  ((-1:ℂ)^r.1.val*lam p.1^(3*r.1.val))*D p.1 (lastIndex S r.2) p.2

def readBase (lam:Fin w→ℂ) (D:Fin w→Matrix N (Fin a) ℂ) :
    Matrix (Fin g) (Fin w × Fin a) ℂ := fun o p =>
  ∑ t:Fin (d+1),((-1:ℂ)^t.val*lam p.1^(3*t.val))*
    D p.1 (rowIndex S 1 (shortOut d o t.rev)) p.2

theorem simultaneous_reader (x:N→ℂ) (hn:∀ n,x n≠0)
    (α:N→G→ℂ) (V:Matrix N N ℂ) (lam:Fin w→ℂ)
    (M:Fin w→Matrix (Fin g) (Fin a) ℂ)
    (J:Matrix (Fin w × Fin a) U ℂ)
    (hj:J*samples lam (fun i => V*poleCols x (lam i) α)=1) :
    ∃ F:Reader S,Fixed S F ∧
      ∀ i,leftFactor (lam i) ((F*V)*diagonal (fun n => (x n-lam i)⁻¹)*
        columns S 1 x α)=M i := by
  let D:=fun i => V*poleCols x (lam i) α
  let Z:Matrix (Fin g) (Fin w × Fin a) ℂ:=fun o p => M p.1 o p.2
  let A:=(Z-readBase lam D)*J
  let B:Matrix T G ℂ:=fun r h => A r.1 (r.2.rev,h)
  have he:readBase lam D+A*samples lam D=Z:=by
    unfold A
    rw [Matrix.mul_assoc,show J*samples lam D=1 from hj,Matrix.mul_one,add_comm,sub_add_cancel]
  refine ⟨extended B,extended_fixed B,?_⟩
  intro i
  ext o j
  have hm:=congrArg (fun C:Matrix (Fin g) (Fin w × Fin a) ℂ => C o (i,j)) he
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type] at hm
  change (∑ t:Fin (d+1),(-1:ℂ)^t.val*lam i^(3*t.val)*
    (extended B*V*diagonal (fun n => (x n-lam i)⁻¹)*columns S 1 x α)
      (shortOut d o t.rev) (longIn d j 0))=_
  simp_rw [pole_entry x hn,Matrix.mul_assoc (extended B) V]
  change (∑ t:Fin (d+1),(-1:ℂ)^t.val*lam i^(3*t.val)*
    (extended B*D i) (shortOut d o t.rev) j)=_
  simp_rw [extended_action,mul_add,Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  refine Eq.trans ?_ hm
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro h _
  simp only [B,Fin.rev_rev,samples]
  ring

#print axioms extended_fixed
#print axioms extended_action
#print axioms simultaneous_reader
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank OrderedPathWitness
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {d a g w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "G" => Fin a ⊕ Fin g
local notation "N" => Index S 1
local notation "U" => Fin (d+1) × (Fin a ⊕ Fin g)

def TerminalSpan (lam:Fin w→ℂ) (D:Fin w→Matrix N (Fin a) ℂ) : Prop :=
  ∀ y:Fin a→Fin w→ℂ,∃ A B:G→ℂ,∀ i j,
    (∑ h,(A h+B h*lam j^3)*D j (lastIndex S h) i)=y i j

theorem span_inverse (hd:0<d) (lam:Fin w→ℂ) (D:Fin w→Matrix N (Fin a) ℂ)
    (hs:TerminalSpan lam D) :
    ∃ J:Matrix (Fin w × Fin a) U ℂ,J*samples lam D=1 := by
  let Id:Matrix (Fin w × Fin a) (Fin w × Fin a) ℂ:=1
  choose A B he using fun r => hs (fun i j => Id r (j,i))
  let j1:Fin (d+1):=⟨1,by omega⟩
  let J:Matrix (Fin w × Fin a) U ℂ:=fun r q =>
    (if q.1=0 then A r q.2 else 0)+(if q.1=j1 then -B r q.2 else 0)
  refine ⟨J,?_⟩
  ext r p
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  refine Eq.trans ?_ (he r p.2 p.1)
  apply Finset.sum_congr rfl
  intro h _
  simp only [J,samples,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp [j1]
  ring

def ModelSpan (lam:Fin w→ℂ) (C:Fin g→Fin a→Fin w→ℂ) : Prop :=
  ∀ y:Fin a→Fin w→ℂ,∃ (A B:Fin a→ℂ) (P Q:Fin g→ℂ),∀ i j,
    A i+B i*lam j^3+(∑ l,(P l+Q l*lam j^3)*C l i j)=y i j

theorem scale_span (lam:Fin w→ℂ) (D:Fin w→Matrix N (Fin a) ℂ)
    (c:Fin g→Fin a→Fin w→ℂ) (u:Fin w→Fin a→ℂ) (hn:∀ j i,u j i≠0)
    (hi:∀ j i h,D j (lastIndex S (.inl h)) i=if h=i then u j i else 0)
    (hl:∀ j i l,D j (lastIndex S (.inr l)) i=u j i*c l i j)
    (hs:ModelSpan lam c) : TerminalSpan lam D := by
  intro y
  obtain ⟨A,B,P,Q,he⟩:=hs (fun i j => y i j/u j i)
  refine ⟨Sum.elim A P,Sum.elim B Q,?_⟩
  intro i j
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,hi,hl,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  refine Eq.trans ?_ ((eq_div_iff (hn j i)).mp (he i j))
  rw [add_mul _ (∑ l,(P l+Q l*lam j^3)*c l i j),Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

#print axioms span_inverse
#print axioms scale_span
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Simultaneous rank conditions. Take the diagonal tests for the actual
shared labels first. On their common kernel the prescribed reader is
injective. Interpolate between this reader and the one of full stack
rank, preserving the prescribed columns. -/
namespace ResearchVerification.Friedland.RectH2.ProjectedOwners
open Matrix Module LocalParameters ActualPathBlocks WeightedMoments ActualSupportRank
  ActualGenericCompletion PolynomialRightChart RegularRightChart SharedWeightOpen
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {G H J I K W : Type} [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H] [Fintype I] [Fintype K] [Fintype W]
variable (s : G → ℕ) (t : H → ℕ)

omit [Fintype G] in
theorem motion_fixed (F H:Reader s) (hf:Fixed s F) (hh:Fixed s H) (u:ℂ) :
    Fixed s ((1-u) • F+u • H) := by
  have e (o k c) (h₁ : F o k=c) (h₂ : H o k=c) :
      ((1-u) • F + u • H) o k=c := by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,h₁,h₂]
    ring
  exact ⟨fun o i => e _ _ _ (hf.1 o i) (hh.1 o i),
    fun o i => e _ _ _ (hf.2.1 o i) (hh.2.1 o i),
    fun o i => e _ _ _ (hf.2.2.1 o i) (hh.2.2.1 o i),
    fun o i => e _ _ _ (hf.2.2.2 o i) (hh.2.2.2 o i)⟩

variable (L : I → Matrix W (Input s) ℂ) (lam : I → ℂ)
    (T : (W × Input t → ℂ) →ₗ[ℂ] (K → ℂ))
    (C₀ : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K → ℂ))

def Separate (J : Type) (p : Param t → ℂ) : Prop :=
  ∃ (e : Nodes t ⊕ J ≃ Index s 1) (x : Index s 1 → ℂ) (k : I → Index s 1 → ℂ),
    Function.Injective x ∧ (∀ n,x n≠0) ∧ (∀ o,x (e (.inl o))=node t p o) ∧
    (∀ i n o,x n≠x (e (.inl o)) →
       (k i n-k i (e (.inl o)))/(x n-x (e (.inl o)))= -(k i n*(x (e (.inl o))-lam i)⁻¹)) ∧
    ∃ Q : MvPolynomial (Index s 1 × G) ℂ, Q≠0 ∧ ∀ a,MvPolynomial.eval a Q≠0 →
      ∃ (α : Index s 1 → G → ℂ) (V : Matrix (Index s 1) (Index s 1) ℂ) (F : Reader s),
        (∀ o g,α (e (.inl o)) g = a (e (.inl o),g)) ∧
        V*evaluation s 1 x α=1 ∧ Fixed s F ∧
        (∃ U:Reader s,Fixed s U ∧ (FiniteDeformation.stack (U*V) (U*V*diagonal x)).rank=2*Fintype.card (Output s)) ∧
        ∀ X : Residual s t,
          C₀ (∑ i,((F*V)*diagonal (k i)*columns s 1 x α)*X.val*actualPoleMoment t p (lam i)) =
          screened s t L lam T p X

theorem motion_lift
    (hpath : ∀ g h,s g-t h≤3*t h+1)
    (hC₀ : ∀ X,C₀ (paired s t X)=0)
    (hleft : ∀ p,MvPolynomial.eval p (jointRegular t lam)≠0 → Separate s t L lam T C₀ J p)
    (hdim : ∃ p : Param t → ℂ,MvPolynomial.eval p (jointRegular t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (screened s t L lam T p))≤Fintype.card (Nodes t)) :
    ∃ e : Nodes t ⊕ J ≃ Index s 1, ∀ own : Index s 1 → Bool,
      (∀ o : Nodes t,own (e (.inl o))=true) →
      PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s) (K:=Output t ⊕ Input t) own := by
  classical
  obtain ⟨p,hp,_,ell,hell⟩ := screen_tests s t L lam T 1 one_ne_zero hpath hdim
  obtain ⟨e,x,k,hx,hn,hxy₀,hl,Q,hQ,hopen⟩ := hleft p hp
  refine ⟨e,?_⟩
  intro own hown
  let d:Nodes t→Index s 1:= fun o => e (.inl o)
  have hxy:x ∘ d=node t p:= funext hxy₀
  let z := x ∘ e
  have hze : ∀ o,z (.inl o)=node t p o := hxy₀
  let R:= LinearMap.ker (screened s t L lam T p)
  let C:Nodes t→R →ₗ[ℂ] (G→ℂ) :=
    fun i => (canonicalColumns s t p i).comp R.subtype
  have hC:∀ X:R,(∀ i,ell i (C i X)=0)→X=0:= by
    intro X hX
    apply Subtype.ext
    exact hell X.val (LinearMap.mem_ker.mp X.property) hX
  let:Module.Free ℂ R:= Module.Free.of_divisionRing ℂ R
  obtain ⟨a,ha,hsep⟩:= exists_indexed_weights_with_open (E:=↥R) (G:=G) e
    (Module.finBasis ℂ R) C ell hC Q hQ

  obtain ⟨alpha,V,F,haα,hV',hf,⟨U,hu,hr⟩,hrows⟩ := hopen _ ha
  let a' : Alpha (Nodes t) J G → ℂ :=
    fun q => alpha (e q.1) q.2
  have heq (o : Nodes t) (g : G) :
      a' (.inl o,g)=a (.inl o,g) := by
    simpa only [Equiv.symm_apply_apply] using haα o g
  have hregular:= ((joint_iff t lam p).mp hp).1
  let W:= canonicalInverse t p
  let beta:= weight t p
  have hW:W*evaluation t 0 (x ∘ d) beta=1:= by
    rw [hxy]
    exact canonical_left_inverse t p hregular

  let D:=testLin (canonicalColumns s t p) a'
  let N:=LinearMap.ker D
  let A:=fun B:Reader s => FiniteDeformation.stack (B*V) (B*V*diagonal x)
  let M:Reader s → (↥N →ₗ[ℂ] (K→ℂ)):=fun B =>
    { toFun := fun Y => C₀ (∑ i,((B*V)*diagonal (k i)*columns s 1 x alpha)*
          Y.val.val*actualPoleMoment t p (lam i))
      map_add' := by
        intro Y Z
        simp only [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib,map_add]
      map_smul' := by
        intro c Y
        simp only [Submodule.coe_smul_of_tower,Matrix.mul_smul,Matrix.smul_mul,
          ← Finset.smul_sum,map_smul,RingHom.id_apply] }
  have hj:Function.Injective (M F):=by
    apply (injective_iff_map_eq_zero _).2
    intro B hB
    let Y:=B.val
    have hR:screened s t L lam T p Y=0:=(hrows Y).symm.trans hB
    have ht:testLin (canonicalColumns s t p) a' Y=0:=LinearMap.mem_ker.mp B.property
    let y : R := ⟨Y,LinearMap.mem_ker.mpr hR⟩
    have hy : y=0 := by
      apply hsep y
      intro i
      have hh : testLin C a' y i=0 := congrFun ht i
      simpa only [testLin,LinearMap.coe_mk,AddHom.coe_mk,heq] using hh
    exact Subtype.ext (congrArg (fun z:↥R => z.val) hy)
  obtain ⟨c,hc,hj'⟩:=CrossOpen.compatible (E:=↥N) (N:=K) (A U) (A F) (M U) (M F) hj
  let B:Reader s:=(1-c) • U+c • F
  obtain ⟨h0,h1,hm,h2⟩:=motion_fixed s U F hu hf c
  have hb:(A B).rank=2*Fintype.card (Output s):=by
    have he:A B=(1-c) • A U+c • A F:=by
      unfold A B
      simp only [Matrix.add_mul,Matrix.smul_mul]
      ext i j
      cases i <;> rfl
    refine le_antisymm ((Matrix.rank_le_card_height _).trans ?_) ?_
    · rw [Fintype.card_sum,two_mul]
    · rw [he,← hr];exact hc
  have hM:M B=(1-c) • M U+c • M F:=by
    apply LinearMap.ext
    intro Y
    simp only [M,B,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.coe_mk,
      AddHom.coe_mk,Matrix.add_mul,Matrix.smul_mul,Finset.sum_add_distrib,
      ← Finset.smul_sum,map_add,map_smul]
  rw [← hM] at hj'
  apply PoleRepairLift.spans_of_mixed_poles s t own d hown x hx hn
    alpha beta V W hV' hW B h0 h1 hm h2 hb lam k hl C₀ hC₀ _
    (fun a b he => Sum.inl.inj (e.injective he))
  intro X hX hRepair hdiag
  let Y:Residual s t:= ⟨X,LinearMap.mem_ker.mpr hX⟩
  have ht : testLin (canonicalColumns s t p) a' Y=0 := by
    funext o
    change testLin (canonicalColumns s t p) a' Y o=0
    rw [← JointEvaluationChart.shared_diagonal s t p z hze
      ((regular_iff t p).mp hregular).1 a' Y o]
    rw [← ResidualFactorization.diagonal_reindex s t e z a' W X o]
    have hz : z ∘ e.symm = x := by funext n; simp [z]
    have ha' : LeftRankOpen.leftAlpha s e a' = alpha := by
      funext n g
      simp [LeftRankOpen.leftAlpha,a']
    rw [hz,ha']
    exact hdiag o

  let b:N:=⟨Y,LinearMap.mem_ker.mpr ht⟩
  have he:M B b=0:=by
    have hnode (o:Nodes t):x (d o)=node t p o:=hxy₀ o
    simp only [hxy,hnode] at hRepair
    exact hRepair
  have hz:b=0:=hj' (he.trans (map_zero _).symm)
  exact congrArg (fun v:↥N => v.val.val) hz
#print axioms motion_lift
end
end ResearchVerification.Friedland.RectH2.ProjectedOwners

/-! The exact positive-quotient parent with the separated rank conditions.
Only equal-floor positive residuals need the new reader perturbation. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector LocalPathWitness
  PolynomialRightChart ActualSupportRank ActualGenericCompletion ProjectedOwners
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 7800


def MovingChart (d a g B D q p : ℕ) : Prop :=
  let s:=OrderedPathWitness.balanced d a g
  let t:=OrderedPathWitness.balanced d B D
  ∃ (w : ℕ) (L : Fin w → Matrix (Output s) (Input s) ℂ) (lam : Fin w → ℂ),
    (∀ u,MvPolynomial.eval u (jointRegular t lam)≠0 →
      Separate s t L lam (screen d a g B D) (detect d a g B D) (Fin (q-p)) u) ∧
    ∃ u,MvPolynomial.eval u (jointRegular t lam)≠0 ∧
      a*D ≤ Module.finrank ℂ (LinearMap.range
        ((screened s t L lam (screen d a g B D) u).comp (coords d a g B D).toLinearMap)) + p

theorem moving_partial_lift (d a g B D b T q p : ℕ)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (H:MovingChart d a g B D q p) : Witness b T q p := by
  classical
  let s:= balanced d a g
  let t:= balanced d B D
  have hq':Fintype.card (Index s 1)=q:= by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp':Fintype.card (Index t 0)=p:= by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT':Fintype.card (Output t ⊕ Input t)=T:= by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  obtain ⟨w,L,lam,hleft,u,hu,hr⟩:= H
  have hc : ∀ i j,s i - t j ≤ 3*t j+1 := by
    intro i j
    have hi:= (balanced_bounds d a g i).2
    have hj:= (balanced_bounds d B D j).1
    unfold s t
    omega
  have hd : Module.finrank ℂ
      (LinearMap.ker (screened s t L lam (screen d a g B D) u)) ≤ Fintype.card (Nodes t) := by
    let f:=screened s t L lam (screen d a g B D) u
    have hdim:=f.finrank_range_add_finrank_ker
    have hk:Module.finrank ℂ (Residual s t)=a*D := dim d a g B D
    have hr' : a*D ≤ Module.finrank ℂ (LinearMap.range f) + p := by
      refine hr.trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) p)
      exact LinearMap.range_comp_le_range _ _
    change Module.finrank ℂ (LinearMap.ker f) ≤ Fintype.card (Index t 0)
    rw [hp']
    omega
  obtain ⟨e,h⟩ := motion_lift s t L lam (screen d a g B D) (detect d a g B D)
    hc detect_zero hleft ⟨u,hu,hd⟩
  let own:Index s 1→Bool :=
    (leftOwner (R:=Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hs:= h own (by intro i; simp [own,leftOwner])
  let ep:Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p) = Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp'])
  let eR:Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr:= reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ:Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb'])
  let eK:Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT'])
  exact reindex_axes eJ eK _ hr
#print axioms moving_partial_lift
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank OrderedPathWitness
  PolynomialRightChart RegularRightChart ActualGenericCompletion ProjectedOwners
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300
variable {d a g b e w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

def LooseFits (j:ℕ) (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) : Prop :=
  ∃ (idx:Nodes T ⊕ Fin j ≃ Index S 1) (x:Index S 1→ℂ) (k:Fin w→Index S 1→ℂ),
    Function.Injective x ∧ (∀ n,x n≠0) ∧ (∀ o,x (idx (.inl o))=node T p o) ∧
    (∀ i,∃ v,∀ n,k i n*(x n-lam i)=v) ∧
    ∃ Q : MvPolynomial (Index S 1 × (Fin a ⊕ Fin g)) ℂ,Q≠0 ∧ ∀ y,MvPolynomial.eval y Q≠0 →
      ∃ (α:Index S 1→(Fin a ⊕ Fin g)→ℂ) (V:Matrix (Index S 1) (Index S 1) ℂ) (F:Reader S),
        (∀ o i,α (idx (.inl o)) i=y (idx (.inl o),i)) ∧
        V*evaluation S 1 x α=1 ∧ Fixed S F ∧
        (∃ U:Reader S,Fixed S U ∧ (FiniteDeformation.stack (U*V) (U*V*diagonal x)).rank=2*Fintype.card (Output S)) ∧
        ∀ i,leftFactor (lam i) ((F*V)*diagonal (k i)*columns S 1 x α) = M i

theorem separate_of_loose (j:ℕ) (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) (hp:MvPolynomial.eval p (jointRegular T lam)≠0)
    (h:LooseFits j lam M p) :
    Separate S T (fun i => model d (lam i) (M i)) lam (screen d a g b e) (detect d a g b e)
      (Fin j) p := by
  obtain ⟨idx,x,k,hx,hn,hxy,hk,Q,hQ,hf⟩:=h
  refine ⟨idx,x,k,hx,hn,hxy,?_,Q,hQ,?_⟩
  · intro i n o he
    have hw:=((regularPole_iff T p (lam i)).mp (((joint_iff T lam p).mp hp).2 i)).2 o
    obtain ⟨v,hv⟩:=hk i
    exact chord _ _ _ _ _ (by rw [hxy];exact hw) he ((hv n).trans (hv _).symm)
  · intro y hy
    obtain ⟨α,V,F,ha,hv,hF,hr,hM⟩:=hf y hy
    exact ⟨α,V,F,ha,hv,hF,hr,actual_response lam M p hp x α V F hn hv hF k hk hM⟩

def LooseFactors (d a g b e q p:ℕ) : Prop :=
  let t:=OrderedPathWitness.balanced d b e
  ∃ (w:ℕ) (lam:Fin w→ℂ) (M:Fin w→Matrix (Fin g) (Fin a) ℂ),
    (∀ u,MvPolynomial.eval u (jointRegular t lam)≠0 → LooseFits (q-p) lam M u) ∧
    ∃ u,MvPolynomial.eval u (jointRegular t lam)≠0 ∧
      a*e≤Module.finrank ℂ (LinearMap.range (response lam M u))+p

theorem moving_of_loose (q p:ℕ) (h:LooseFactors d a g b e q p) : MovingChart d a g b e q p := by
  obtain ⟨m,lam,M,hl,u,hu,hr⟩:=h
  refine ⟨m,fun i => model d (lam i) (M i),lam,fun v hv =>
    separate_of_loose (q-p) lam M v hv (hl v hv),u,hu,?_⟩
  rw [model_response lam M u hu]
  exact hr
#print axioms separate_of_loose
#print axioms moving_of_loose
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity
  FourierPoles Chain
set_option maxHeartbeats 5500000
set_option maxRecDepth 7800

def LooseOpposite : Prop := ∀ d a g B D p:ℕ, 0<d → 0<g → 3*a<4*g →
  p=3*((d+1)*a+d*g)+2*(a+g) → p=3*((d+1)*B+d*D)+(B+D) →
  0<a → 0<B → 0<D → a*D≤g*B+p →
  ((a<g ∧ B<D ∧ a*B+p<a*D) ∨ (g<a ∧ D<B ∧ g*D+p<a*D)) →
  LooseFactors d a g B D p p


theorem positive_moving_block (h:LooseOpposite) (d a g B D b T p:ℕ)
    (hd:0<d) (hg:0<g) (hr:3*a<4*g) (he:0<D)
    (hq:p=3*((d+1)*a+d*g)+2*(a+g))
    (hb':b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (hs:0≤ slack b T p p) : Witness b T p p := by
  by_cases ht:a*D≤ min a g*min D B+p
  · exact partial_lift d a g B D b T p p hq hb' hp hT
      (singleton_chart d a g B D p hq hp ht)
  have hcap:=common_budget d a g B D b T p p hq hb' hp hT hs
  have ha:0<a:=by
    by_contra! hu
    simp [show a=0 by omega] at ht
  have hb:0<B:=by
    by_contra! hu
    rw [show B=0 by omega,mul_zero,zero_add] at hcap
    omega
  apply moving_partial_lift d a g B D b T p p hq hb' hp hT
  apply moving_of_loose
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

theorem positive_by_motion (small:LooseOpposite) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  intro b c hb _ hc r u k R J h
  obtain ⟨hs,he,_,hd⟩:=h
  obtain ⟨_,hk,_,hJ,hq,hb',hp,hc',_,hS⟩:=global_path_parameters b c hb (by omega) hc
  change 0<k at hk
  change 0<J at hJ
  change r=3*u+2*k at hq
  change r=3*R+J at hp
  change BoundedWitness b c r
  rcases le_or_gt (4*(k-u%k)) (3*(u%k)) with h|h
  · exact extra_split extra_done b c hb hs hc h
  apply bounded_of_complex
  apply full_owner_witness

  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hJ
  apply positive_moving_block small (u/k) (u%k) (k-u%k) (R%J) (J-R%J) b c r hd
    (Nat.sub_pos_of_lt (Nat.mod_lt u hk)) h (Nat.sub_pos_of_lt (Nat.mod_lt R hJ))
    _ _ _ _ hS
  · rw [hl',hl];exact hq
  · rw [hl',hl];exact hb'
  · rw [he,ht',ht];exact hp
  · rw [he,ht',ht];exact hc'

theorem rect_from_motion (h:LooseOpposite) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 :=
  rect_after_strip.mpr ⟨lower_by_extra extra_done,positive_by_motion h⟩
#print axioms rect_from_motion
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Shared-pole prescription in the low direction. Two possible marked
nodes per assigned low group suffice. If the cubic evaluations lie in
the first span, switch ONE node with nonzero residue. Uniqueness for the
union forces that residue to vanish, a contradiction. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open AllocatedInterpolation
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
variable {L P:Type} [Fintype L] [Fintype P]

def affineCauchy (z:L→ℂ) (lam:P→ℂ) (f:P→ℂ) : Prop :=
  ∃ (c:ℂ) (a:L→ℂ),∀ j,c+∑ i,a i*(z i-lam j)⁻¹=f j

theorem change_marker (z:L→ℂ) (lam:P→ℂ)
    (hz:Function.Injective z) (hl:Function.Injective lam)
    (hd:∀ i j,z i≠lam j) (hc:Fintype.card L+1<Fintype.card P)
    (f:P→ℂ) (c:ℂ) (a:L→ℂ) (he:∀ j,c+∑ i,a i*(z i-lam j)⁻¹=f j)
    (i:L) (ha:a i≠0) (u:ℂ) (hu:∀ k,u≠z k) (hw:∀ j,u≠lam j)
    [DecidableEq L] :
    ¬affineCauchy (Function.update z i u) lam f := by
  rintro ⟨b,v,hv⟩
  let Z:Option L→ℂ:=fun k => match k with
    | none => u
    | some t => z t
  have hi:Function.Injective Z:=by
    rintro (_|k) (_|l) h
    · rfl
    · exact (hu l h).elim
    · exact (hu k h.symm).elim
    · exact congrArg some (hz h)
  have hn (k:Option L) (j:P):Z k≠lam j:=by
    cases k with
    | none => exact hw j
    | some t => exact hd t j
  let A:Option L→ℂ:=fun k => match k with
    | none => -v i
    | some t => a t-(if t=i then 0 else v t)
  have eq (j:P):c-b+∑ t,A t*(Z t-lam j)⁻¹=0:=by
    have hv' : (∑ t,v t*(Function.update z i u t-lam j)⁻¹) =
        (∑ t,(if t=i then 0 else v t)*(z t-lam j)⁻¹)+v i*(u-lam j)⁻¹:=by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun t => (if t=i then 0 else v t)*(z t-lam j)⁻¹)
          (Finset.mem_univ i)]
      simp only [Function.update_self,if_true,zero_mul,add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have hti:= (Finset.mem_erase.mp ht).1
      rw [Function.update_of_ne hti,if_neg hti]
    have ht:=hv j
    rw [hv'] at ht
    rw [Fintype.sum_option]
    simp only [A,Z,sub_mul,Finset.sum_sub_distrib,neg_mul]
    linear_combination (he j) - ht
  have hs:=constant_residues_zero Z lam hi hl hn
    (by rw [Fintype.card_option];exact hc) (c-b) A eq
  apply ha
  simpa [A] using hs.2 (some i)

theorem two_markers (z:L→Bool→ℂ) (lam:P→ℂ) (f:P→ℂ)
    (hz:Function.Injective (fun t:L × Bool => z t.1 t.2))
    (hl:Function.Injective lam) (hd:∀ i b j,z i b≠lam j)
    (hc:Fintype.card L+1<Fintype.card P) (hf:Function.Injective f) :
    ∃ s:L→Bool, ¬affineCauchy (fun i => z i (s i)) lam f := by
  classical
  let x:=fun i => z i false
  by_cases h:affineCauchy x lam f
  · obtain ⟨c,a,he⟩:=h
    have ha:∃ i,a i≠0:=by
      by_contra! h0
      have hv (j:P):c=f j:=by simpa [h0] using he j
      have ht:Subsingleton P:=⟨fun i j => hf ((hv i).symm.trans (hv j))⟩
      have hu:=Fintype.card_le_one_iff_subsingleton.mpr ht
      omega
    obtain ⟨i,hi⟩:=ha
    have hx:Function.Injective x:=by
      intro j k heq
      have hs:(j,false)=(k,false):=hz heq
      exact congrArg Prod.fst hs
    have hu (k:L):z i true≠x k:=by
      intro ht
      have hs:(i,true)=(k,false):=hz ht
      exact Bool.noConfusion (congrArg Prod.snd hs)
    refine ⟨fun t => if t=i then true else false,?_⟩
    have hs : (fun t => z t (if t=i then true else false))=Function.update x i (z i true):=by
      funext t
      by_cases ht:t=i
      · subst t;simp
      · rw [Function.update_of_ne ht,if_neg ht]
    rw [hs]
    exact change_marker x lam hx hl (fun j => hd j false) hc f c a he i hi (z i true) hu (hd i true)
  · exact ⟨fun _ => false,h⟩

def mixedEvaluation (z:L→ℂ) (lam f:P→ℂ) :
    (Unit ⊕ (Unit ⊕ L)→ℂ) →ₗ[ℂ] (P→ℂ) where
  toFun v j := v (.inl ())*f j+interpolation z lam (fun t => v (.inr t)) j
  map_add' v w:=by
    funext j
    change (v (.inl ())+w (.inl ()))*f j+
      interpolation z lam ((fun t => v (.inr t))+(fun t => w (.inr t))) j=_
    rw [add_mul,map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c v:=by
    funext j
    change (c*v (.inl ()))*f j+interpolation z lam (c • fun t => v (.inr t)) j=_
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem mixed_surjective (z:L→ℂ) (lam f:P→ℂ)
    (hz:Function.Injective z) (hl:Function.Injective lam) (hd:∀ i j,z i≠lam j)
    (hc:Fintype.card P=Fintype.card L+2) (hf:¬affineCauchy z lam f) :
    Function.Surjective (mixedEvaluation z lam f) := by
  let M:=mixedEvaluation z lam f
  have hi:Function.Injective M:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    let r:=v (.inl ())
    let c:=v (.inr (.inl ()))
    let a:=fun i => v (.inr (.inr i))
    have he (j:P):r*f j+(c+∑ i,a i*(z i-lam j)⁻¹)=0:=
      congrFun (LinearMap.mem_ker.mp hv) j
    have hr:r=0:=by
      by_contra hn
      apply hf
      refine ⟨-r⁻¹*c,fun i => -r⁻¹*a i,?_⟩
      intro j
      simp only [mul_assoc]
      rw [← Finset.mul_sum,← mul_add,eq_neg_of_add_eq_zero_left
        ((add_comm _ _).trans (he j)),neg_mul_neg,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    have h0:=constant_residues_zero z lam hz hl hd (by omega) c a (by simpa [hr] using he)
    have hv0:v=0:=by
      funext t
      rcases t with ⟨⟩|⟨⟩|i
      · exact hr
      · exact h0.1
      · exact h0.2 i
    rw [hv0]
    exact Submodule.zero_mem _
  change Function.Surjective M
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi]
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_unit]
  omega

#print axioms change_marker
#print axioms two_markers
#print axioms mixed_surjective
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open AllocatedInterpolation
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 6700
variable {L P:Type} [Fintype L] [Fintype P]

/-- One marked node in each group. The chosen nodes work for all target
vectors, and therefore for all rows of the left matrix at the same time. -/
theorem one_per_group (z:L→Bool→ℂ) (lam:P→ℂ)
    (hz:Function.Injective (fun t:L × Bool => z t.1 t.2))
    (hl:Function.Injective lam) (hd:∀ i b j,z i b≠lam j)
    (hc:Fintype.card P=Fintype.card L+2) (hf:Function.Injective (fun i => lam i^3)) :
    ∃ s:L→Bool, ∀ y:P→ℂ, ∃ (a c:ℂ) (v:L→ℂ),
      ∀ j, a*lam j^3+(c+∑ i,v i*(z i (s i)-lam j)⁻¹)=y j := by
  obtain ⟨s,hs⟩:=two_markers z lam _ hz hl hd (by omega) hf
  have hz':Function.Injective (fun i => z i (s i)):=by
    intro j k he
    have he':(j,s j)=(k,s k):=hz he
    exact congrArg Prod.fst he'
  refine ⟨s,?_⟩
  intro y
  obtain ⟨v,hv⟩:=mixed_surjective _ _ _ hz' hl (fun i => hd i (s i)) hc hs y
  exact ⟨v (.inl ()),v (.inr (.inl ())),fun i => v (.inr (.inr i)),fun j => congrFun hv j⟩

abbrev PairInput := Bool ⊕ (Bool × Bool)
abbrev Three := Fin 3
def pairEval (z:Bool→ℂ) (lam t:Three→ℂ) :
    (PairInput→ℂ) →ₗ[ℂ] (Bool × Three→ℂ) where
  toFun v x := v (.inr (x.1,false))+v (.inr (x.1,true))*t x.2+
    (v (.inl false)+v (.inl true)*t x.2)*(z x.1-lam x.2)⁻¹
  map_add' u v:=by funext i;simp only [Pi.add_apply];ring
  map_smul' c u:=by funext i;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem affine_zero (t:Three→ℂ) (hi:Function.Injective t)
    (c d:ℂ) (h:∀ j,c+d*t j=0) : c=0 ∧ d=0 := by
  have hd:d*(t 0-t 1)=0:=by linear_combination h 0-h 1
  have hz: d=0:=(mul_eq_zero.mp hd).resolve_right
    (sub_ne_zero.mpr (hi.ne (by decide : (0:Three)≠1)))
  exact ⟨by simpa [hz] using h 0,hz⟩

theorem cubic_square (t:Three→ℂ) (hi:Function.Injective t)
    (a b c:ℂ) (h:∀ j,a+b*t j+c*(t j)^2=0) : c=0 := by
  have hd (i j:Three) (hij:i≠j) : b+c*(t i+t j)=0:=by
    apply (mul_eq_zero.mp (show (b+c*(t i+t j))*(t i-t j)=0 by
      linear_combination h i-h j)).resolve_right
    exact sub_ne_zero.mpr (hi.ne hij)
  have hc:c*(t 1-t 2)=0:=by
    linear_combination hd 0 1 (by decide)-hd 0 2 (by decide)
  exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr (hi.ne (by decide : (1:Three)≠2)))

/-- Two high groups can share a single low group in the three-pole
branch. Their two residuals read the SAME two free coefficients. -/
theorem two_per_group (z:Bool→ℂ) (lam t:Three→ℂ)
    (hz:Function.Injective z) (hl:Function.Injective lam)
    (hne:∀ i j,z i≠lam j) (hi:Function.Injective t) :
    Function.Surjective (pairEval z lam t) := by
  let M:=pairEval z lam t
  have hm:Function.Injective M:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    let a:=v (.inl false)
    let b:=v (.inl true)
    let c:=fun i => v (.inr (i,false))
    let d:=fun i => v (.inr (i,true))
    have he (i:Bool) (j:Three):
        c i+d i*t j+(a+b*t j)*(z i-lam j)⁻¹=0:=
      congrFun (LinearMap.mem_ker.mp hv) (i,j)
    have hh (y:Three→ℂ):∃ A B:ℂ,∀ j,(a+b*t j)*y j=A+B*t j:=by
      obtain ⟨w,hw⟩:=interpolation_surjective z lam hz hl hne (by decide) y
      refine ⟨a*w (.inl ())-w (.inr false)*c false-w (.inr true)*c true,
        b*w (.inl ())-w (.inr false)*d false-w (.inr true)*d true,?_⟩
      intro j
      have hu:w (.inl ())+∑ i:Bool,w (.inr i)*(z i-lam j)⁻¹=y j:=congrFun hw j
      rw [Fintype.sum_bool] at hu
      rw [← hu]
      linear_combination w (.inr false)*he false j+w (.inr true)*he true j
    obtain ⟨A,B,hB⟩:=hh t
    have hb:b=0:=cubic_square t hi (-A) (a-B) b (by
      intro j
      linear_combination hB j)
    obtain ⟨C,D,hD⟩:=hh (fun j => (t j)^2)
    have ha:a=0:=cubic_square t hi (-C) (-D) a (by
      intro j
      have hu:=hD j
      rw [hb,zero_mul,add_zero] at hu
      linear_combination hu)
    have hcd (i:Bool) : c i=0 ∧ d i=0:=affine_zero t hi (c i) (d i)
      (by intro j;simpa [ha,hb] using he i j)
    have hv0:v=0:=by
      funext x
      rcases x with i|⟨i,j⟩
      · cases i
        · exact ha
        · exact hb
      · cases j
        · exact (hcd i).1
        · exact (hcd i).2
    rw [hv0]
    exact Submodule.zero_mem _
  change Function.Surjective M
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hm,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]
  decide

#print axioms one_per_group
#print axioms two_per_group
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Simultaneous coefficients for all high groups. Both formulas use
a single collection of low coefficients indexed by the low groups. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6100
variable {a g m:ℕ}

theorem high_assignment (E:Fin a ↪ Fin g × Bool)
    (z:Fin g→Bool→ℂ) (hz:∀ l,Function.Injective (z l))
    (lam:Three→ℂ) (hl:Function.Injective lam) (ht:Function.Injective (fun j => lam j^3))
    (hne:∀ l i j,z l i≠lam j) (y:Fin a→Three→ℂ) :
    ∃ (A B:Fin a→ℂ) (C D:Fin g→ℂ),∀ i j,
      A i+B i*lam j^3+(C (E i).1+D (E i).1*lam j^3)*(z (E i).1 (E i).2-lam j)⁻¹=y i j := by
  classical
  let Y:=Function.extend E y 0
  have hy (i:Fin a):Y (E i)=y i:=E.injective.extend_apply _ _ i
  have ex (l:Fin g):∃ v:PairInput→ℂ,pairEval (z l) lam (fun j => lam j^3) v=
      fun r:Bool × Three => Y (l,r.1) r.2:=
    two_per_group (z l) lam _ (hz l) hl (hne l) ht _
  choose v hv using ex
  refine ⟨fun i => v (E i).1 (.inr ((E i).2,false)),fun i => v (E i).1 (.inr ((E i).2,true)),
    fun l => v l (.inl false),fun l => v l (.inl true),?_⟩
  intro i j
  rw [← hy i]
  exact congrFun (hv (E i).1) ((E i).2,j)

theorem low_assignment (E:Fin a × Fin m ↪ Fin g)
    (z:Fin g→Bool→ℂ) (hz:Function.Injective (fun t:Fin g × Bool => z t.1 t.2))
    (lam:Fin (m+1+1)→ℂ) (hl:Function.Injective lam)
    (ht:Function.Injective (fun j => lam j^3)) (hne:∀ l i j,z l i≠lam j) :
    ∃ s:Fin a→Fin m→Bool,∀ y:Fin a→Fin (m+1+1)→ℂ,
      ∃ (A B:Fin a→ℂ) (C:Fin g→ℂ),∀ i j,
        A i+B i*lam j^3+(∑ k:Fin m,C (E (i,k))*(z (E (i,k)) (s i k)-lam j)⁻¹)=y i j := by
  classical
  let Z:=fun i k => z (E (i,k))
  have hi (i:Fin a):Function.Injective (fun t:Fin m × Bool => Z i t.1 t.2):=by
    intro t u he
    have hv : (E (i,t.1),t.2)=(E (i,u.1),u.2):=hz he
    exact Prod.ext (congrArg Prod.snd (E.injective (congrArg Prod.fst hv))) (congrArg (fun p:Fin g × Bool => p.2) hv)
  choose s hs using fun i => one_per_group (Z i) lam (hi i) hl
    (fun k => hne (E (i,k))) (by simp) ht
  refine ⟨s,?_⟩
  intro y
  choose B A v hv using fun i => hs i (y i)
  let C:=Function.extend E (fun p => v p.1 p.2) 0
  have hc (i:Fin a) (k:Fin m):C (E (i,k))=v i k:=E.injective.extend_apply _ _ (i,k)
  refine ⟨A,B,C,?_⟩
  intro i j
  simp_rw [hc]
  rw [add_comm (A i),add_assoc]
  exact hv i j
#print axioms low_assignment
#print axioms high_assignment
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! A triangular evaluation chart with one fixed array of coefficients for
all poles. The two marked nodes in every short group are actual nodes
of the shared-label set. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank OrderedPathWitness
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 8000
variable {d a g w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "G" => Fin a ⊕ Fin g
local notation "N" => Index S 1
local notation "U" => Fin (d+1) × (Fin a ⊕ Fin g)

def tag (d:ℕ) (b:Bool) : Fin (3*d+1+1) :=
  ⟨if b then 1 else 0,by split <;> omega⟩

theorem model_rank (x:N→ℂ) (hx:Function.Injective x)
    (lam:Fin w→ℂ) (hl:Function.Injective lam)
    (ht:Function.Injective (fun i => lam i^3))
    (hs:∀ j n,x n≠lam j) (hw:Alloc w a g) :
    ∃ c:Fin g→Fin (3*d+1+1)→Fin a→ℂ,
    ModelSpan lam (fun l i j => ∑ t,c l t i*(x ⟨.inr l,t⟩-lam j)⁻¹) := by
  let z:=fun (l:Fin g) b => x ⟨.inr l,tag d b⟩
  have hz:Function.Injective (fun t:Fin g × Bool => z t.1 t.2):=by
    rintro ⟨l,b⟩ ⟨l',b'⟩ he
    have h: (⟨.inr l,tag d b⟩:N)=⟨.inr l',tag d b'⟩:=hx he
    have h₁:l=l':=Sum.inr.inj (congrArg (fun n:N => n.1) h)
    subst l'
    have h₂:tag d b=tag d b':=eq_of_heq (Sigma.mk.inj h).2
    cases b <;> cases b' <;> simp [tag] at h₂ ⊢
  have he:∀ l b j,z l b≠lam j:=fun l b j => hs j _
  rcases hw with ⟨m,rfl,⟨E⟩⟩|⟨rfl,⟨E⟩⟩
  · obtain ⟨s,ha⟩:=low_assignment E z hz lam hl ht he
    let c:=fun (l:Fin g) (t:Fin (3*d+1+1)) (i:Fin a) =>
      ∑ k:Fin m,if l=E (i,k) then if t=tag d (s i k) then (1:ℂ) else 0 else 0
    refine ⟨c,?_⟩
    intro y
    obtain ⟨A,B,C,h⟩:=ha y
    refine ⟨A,B,C,0,?_⟩
    intro i j
    refine Eq.trans ?_ (h i j)
    congr 1
    simp only [c,Pi.zero_apply,zero_mul,add_zero,Finset.sum_mul]
    conv_lhs => enter [2,l,2];rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]

    simp only [ite_mul,zero_mul,one_mul,mul_ite,mul_zero]
    simp [z]
  · have hz':∀ l,Function.Injective (z l):=fun l i j hij =>
      congrArg (fun t:Fin g × Bool => t.2) (hz (a₁:=(l,i)) (a₂:=(l,j)) hij)
    let c:=fun (l:Fin g) (t:Fin (3*d+1+1)) (i:Fin a) =>
      if l=(E i).1 then if t=tag d (E i).2 then (1:ℂ) else 0 else 0
    refine ⟨c,?_⟩
    intro y
    obtain ⟨A,B,C,D,h⟩:=high_assignment E z hz' lam hl ht he y
    refine ⟨A,B,C,D,?_⟩
    intro i j
    refine Eq.trans ?_ (h i j)
    simp [c,z,ite_mul,mul_ite]

theorem model_inverse (hd:0<d) (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (lam:Fin w→ℂ) (hl:Function.Injective lam)
    (ht:Function.Injective (fun i => lam i^3)) (hz:∀ i,lam i≠0)
    (hs:∀ j n,x n≠lam j) (hw:Alloc w a g) :
    ∃ (α:N→G→ℂ) (V:Matrix N N ℂ) (J:Matrix (Fin w × Fin a) U ℂ),
      V*evaluation S 1 x α=1 ∧ J*samples lam (fun i => V*poleCols x (lam i) α)=1 := by
  obtain ⟨c,hc⟩:=model_rank x hx lam hl ht hs hw
  let α:=triangularAlpha S (mixAlpha x c)
  obtain ⟨V,hv,h⟩:=terminal_table x hx hn c
  have h' :=fun j => h (lam j) (hz j) (hs j)
  obtain ⟨J,hj⟩:=span_inverse hd lam (fun i => V*poleCols x (lam i) α)
    (scale_span lam _ _ (fun j => highScale x (lam j)) (fun j i => (h' j i).1)
      (fun j i => (h' j i).2.1) (fun j i => (h' j i).2.2) hc)
  exact ⟨α,V,J,hv,hj⟩
#print axioms model_rank
#print axioms model_inverse
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Intersection of the open rank conditions in the common left weights.
The stack and the prescribed pole columns use the same evaluation inverse.
The two readers will subsequently be joined by the linear deformation. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments EvaluationChart LeftStackedRank ProjectedOwners
  OrderedPathWitness MvPolynomial LeftRankOpen ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 8500
variable {d a g w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "G" => Fin a ⊕ Fin g
local notation "N" => Index S 1
local notation "U" => Fin (d+1) × (Fin a ⊕ Fin g)
local notation "P" => Index S 1 × (Fin a ⊕ Fin g)
local notation "Y" => MvPolynomial P ℂ
local notation "H" => Fin w × Fin a

theorem sample_open (x:N→ℂ) (lam:Fin w→ℂ)
    (α:N→G→ℂ) (V₀:Matrix N N ℂ) (J:Matrix H U ℂ)
    (hv₀:V₀*evaluation S 1 x α=1)
    (hj:J*samples lam (fun i => V₀*poleCols x (lam i) α)=1) :
    ∃ Q:Y,Q≠0 ∧ ∀ (y:P→ℂ),eval y Q≠0 → ∀ V:Matrix N N ℂ,
      V*evaluation S 1 x (fun n t => y (n,t))=1 →
      ∃ J':Matrix H U ℂ,J'*samples lam (fun i => V*poleCols x (lam i) (fun n t => y (n,t)))=1 := by
  classical
  let E:Matrix N N Y:=fun i j => X (i,j.1)*C ((x i)⁻¹)*C ((x i)^j.2.val)
  let B:Fin w→Matrix N (Fin a) Y:=fun i n j => X (n,.inl j)*C ((x n-lam i)⁻¹)
  let W:Matrix U H Y:=fun r p =>
    C ((-1:ℂ)^r.1.val*lam p.1^(3*r.1.val))*(E.adjugate*B p.1) (lastIndex S r.2) p.2
  let JM:Matrix H U Y:=J.map C
  let K:Matrix H H Y:=JM*W
  let D: (P→ℂ) → Matrix N N ℂ → Matrix U H ℂ :=
    fun y V => samples lam (fun i => V*poleCols x (lam i) (fun n t => y (n,t)))
  have ep (y:P→ℂ): E.map (eval y)=evaluation S 1 x (fun n t => y (n,t)):=by
    ext i j
    rw [Matrix.map_apply]
    simp [E,evaluation]
  have eb (y:P→ℂ) (i:Fin w): (B i).map (eval y)=poleCols x (lam i) (fun n t => y (n,t)):=by
    ext j k
    rw [Matrix.map_apply]
    simp [B,poleCols]
  have hK (y:P→ℂ) (V:Matrix N N ℂ) (hv:V*E.map (eval y)=1) :
      K.map (eval y)=eval y E.det • (J*D y V) := by
    have hadj:E.adjugate.map (eval y)=eval y E.det • V:=by
      have hm:=(eval y).map_adjugate E
      simp only [RingHom.mapMatrix_apply] at hm
      rw [hm,RingHom.map_det,RingHom.mapMatrix_apply]
      have hEV:=mul_eq_one_comm.mp hv
      calc
        _ = (E.map (eval y)).adjugate*(E.map (eval y)*V):=by rw [hEV,Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    have hB (i:Fin w): (E.adjugate*B i).map (eval y)=eval y E.det •
        (V*poleCols x (lam i) (fun n t => y (n,t))):=by
      rw [Matrix.map_mul,hadj,eb,Matrix.smul_mul]
    have hJ:JM.map (eval y)=J:=by ext; simp [JM]
    unfold K
    rw [Matrix.map_mul,hJ,← Matrix.mul_smul]
    congr 1
    ext r p
    change eval y (C ((-1:ℂ)^r.1.val*lam p.1^(3*r.1.val))*
      (E.adjugate*B p.1) (lastIndex S r.2) p.2)=_
    rw [map_mul,eval_C]
    have hh:=congrArg (fun Q:Matrix N (Fin a) ℂ => Q (lastIndex S r.2) p.2) (hB p.1)
    simp only [Matrix.map_apply] at hh
    rw [hh]
    simp only [D,samples,Matrix.smul_apply,smul_eq_mul]
    ring
  let y₀:P→ℂ:=fun v => α v.1 v.2
  have hv:V₀*E.map (eval y₀)=1:=by rw [ep];exact hv₀
  have hd:eval y₀ E.det≠0:=by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hv
  have hn:eval y₀ K.det≠0:=by
    have he:J*D y₀ V₀=1:=hj
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hK y₀ V₀ hv,he,
      Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ hd
  refine ⟨K.det,fun h => hn (by rw [h,map_zero]),?_⟩
  intro y hy V hv'
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hK y V (by rw [ep];exact hv'),
    Matrix.det_smul] at hy
  have hunit:=isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hy)
  refine ⟨(J*D y V)⁻¹*J,?_⟩
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ hunit

theorem prescribe_all (hd:0<d) (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (lam:Fin w→ℂ) (hl:Function.Injective lam)
    (ht:Function.Injective (fun i => lam i^3)) (hz:∀ i,lam i≠0)
    (hs:∀ j n,x n≠lam j) (hw:Alloc w a g) (M:Fin w→Matrix (Fin g) (Fin a) ℂ) :
    ∃ Q:Y,Q≠0 ∧ ∀ y:P→ℂ,eval y Q≠0 →
      ∃ (V:Matrix N N ℂ) (F:Reader S),
        V*evaluation S 1 x (fun n t => y (n,t))=1 ∧ Fixed S F ∧
        (∃ A:Reader S,Fixed S A ∧
          (FiniteDeformation.stack (A*V) (A*V*diagonal x)).rank=2*Fintype.card (Output S)) ∧
        ∀ i,leftFactor (lam i) ((F*V)*diagonal (fun n => (x n-lam i)⁻¹)*
          columns S 1 x (fun n t => y (n,t)))=M i := by
  obtain ⟨α,V₀,J,hv₀,hj⟩:=model_inverse hd x hx hn lam hl ht hz hs hw
  obtain ⟨Q,hQ,ho⟩:=sample_open x lam α V₀ J hv₀ hj
  have hw':0<w:=by rcases hw with ⟨m,h,_⟩|⟨h,_⟩ <;> omega
  let i:Fin w:=⟨0,hw'⟩
  obtain ⟨R,hR,hr⟩:=prescribed_pole x hx hn (lam i) (hz i) (hs i) 0
  refine ⟨Q*R,mul_ne_zero hQ hR,?_⟩
  intro y hy
  rw [map_mul] at hy
  obtain ⟨V,A,hv,ha,hrank,_⟩:=hr y (right_ne_zero_of_mul hy)
  obtain ⟨J',hj'⟩:=ho y (left_ne_zero_of_mul hy) V hv
  obtain ⟨F,hf,h⟩:=simultaneous_reader x hn (fun n t => y (n,t)) V lam M J' hj'
  exact ⟨V,F,hv,hf,⟨A,ha,hrank⟩,h⟩
#print axioms sample_open
#print axioms prescribe_all
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Full positive quotient and the original rectangular H2. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart ProjectedOwners
  LocalParameters PartialTangent UnequalFloorWitness DenseSupportWitness BinaryDetector LocalPathWitness
  OrderedPathWitness PolynomialRightChart RegularRightChart ActualGenericCompletion ActualSupportRank
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 7200
variable {d a g b e w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

theorem all_shared_left (hd₀:0<d) (p:ℕ) (hq:p=3*((d+1)*a+d*g)+2*(a+g))
    (hp:p=3*((d+1)*b+d*e)+(b+e)) (lam:Fin w→ℂ)
    (hl:Function.Injective lam) (ht:Function.Injective (fun i => lam i^3)) (hz:∀ i,lam i≠0)
    (hw:Alloc w a g)
    (M:Fin w→Matrix (Fin g) (Fin a) ℂ) (u:Param T→ℂ)
    (hu:MvPolynomial.eval u (jointRegular T lam)≠0) :
    LooseFits (p-p) lam M u := by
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
  obtain ⟨Q,hQ,hopen⟩:=prescribe_all hd₀ x hx hnx lam hl ht hz hxz hw M
  refine ⟨idx,x,fun i n => (x n-lam i)⁻¹,hx,hnx,?_,?_,Q,hQ,?_⟩
  · intro o
    change node T u (f.symm (f o))=_
    rw [f.symm_apply_apply]
  · exact fun i => ⟨1,fun n => inv_mul_cancel₀ (sub_ne_zero.mpr (hxz i n))⟩
  intro y hyv
  obtain ⟨V,F,hv,hf,hr,he⟩:=hopen y hyv
  exact ⟨fun n t => y (n,t),V,F,fun _ _ => rfl,hv,hf,hr,he⟩

theorem opposite_done : LooseOpposite := by
  intro d a g b e p hd hg h hq hp ha hb he hcap hop
  have hr:ResponseRank d a g b e:=by
    rcases hop with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
    · exact low_response ha hb h₁.le h₂.le
    · exact high_response hg he h₁.le h₂.le h
  obtain ⟨w,lam,M,hw,hl,ht,hz,u,hu,hmin⟩:=hr
  refine ⟨w,lam,M,fun v hv => all_shared_left hd p hq hp lam hl ht hz hw M v hv,u,hu,?_⟩
  omega

theorem rectangular_h2 :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 :=
  rect_from_motion opposite_done

#print axioms all_shared_left
#print axioms opposite_done
#print axioms rectangular_h2
end
end ResearchVerification.Friedland.RectH2.CommonFloor
