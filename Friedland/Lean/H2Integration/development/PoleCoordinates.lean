import SharedComplete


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
variable (s:G→ℕ)
local notation "N" => Index s 1
local notation "L" => (∀ l:Fin g, Fin (3*s (.inr l)+1+1) → Fin a → ℂ)

def triangularAlpha (β:L) (r:N) (h:G) : ℂ :=
  match r,h with
  | ⟨.inl j,_⟩,.inl i => if j=i then 1 else 0
  | ⟨.inl _,_⟩,.inr _ => 0
  | ⟨.inr l,t⟩,.inl i => β l t i
  | ⟨.inr l,_⟩,.inr l' => if l=l' then 1 else 0

def groupAction (v:N→ℂ) (h:G) (z:ℂ) :=
  ∑ t:Fin (3*s h+1+1),z^t.val*v ⟨h,t⟩

theorem triangular_action (x:N→ℂ) (β:L) (v:N→ℂ) (i:N) :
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

theorem action_high (x:N→ℂ) (β:L) (v:N→ℂ) (i:Fin a) (k:Fin (3*s (.inl i)+1+1)) :
    (evaluation s 1 x (triangularAlpha s β) *ᵥ v) ⟨.inl i,k⟩ =
      (x ⟨.inl i,k⟩)⁻¹*groupAction s v (.inl i) (x ⟨.inl i,k⟩) := by
  rw [triangular_action]
  simp [triangularAlpha,ite_mul]

theorem action_low (x:N→ℂ) (β:L) (v:N→ℂ) (l:Fin g) (k:Fin (3*s (.inr l)+1+1)) :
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

theorem triangular_left (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0) (β:L) :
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
local notation "L" => (∀ l:Fin g, Fin (3*S (.inr l)+1+1) → Fin a → ℂ)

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

def columnPoly (x:N→ℂ) (β:L) (w:ℂ) (i:Fin a) :
    Fin a ⊕ Fin g → Polynomial ℂ
  | .inl j => if j=i then poleInterpolant (ownerNodes S x (.inl i)) w else 0
  | .inr l => lowResidual (ownerNodes S x (.inl i)) (ownerNodes S x (.inr l))
      (fun k => β l k i) w

theorem column_coefficients (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (β:L) (V:Matrix N N ℂ) (hv:V*evaluation S 1 x (triangularAlpha S β)=1)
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
        exact Nat.succ_le_succ (pole_degree _ (owner_inj S x hx (.inl i)) w)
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
        simp only [P,columnPoly,ite_true,hh,rhs,triangularAlpha,ownerNodes,one_mul]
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
local notation "L" => (∀ l:Fin g, Fin (3*S (.inr l)+1+1) → Fin a → ℂ)

def mixAlpha (x:N→ℂ) (c:L) : L :=
  fun l t i => betaWeight (ownerNodes S x (.inl i)) (ownerNodes S x (.inr l))
    (fun j => c l j i) t

def highScale (x:N→ℂ) (w:ℂ) (i:Fin a) :=
  -(w/(Lagrange.nodal Finset.univ (ownerNodes S x (.inl i))).eval w)

theorem terminal_table (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (c:L) :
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
      exact Sum.noConfusion (congrArg Sigma.fst e)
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
  pick (rowIndex S 1)+(pick (shortRow d a g)).transpose*B*pick (lastIndex S)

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
  have he:R*(extended B*D)=R*(pick (rowIndex S 1)*D)+B*(pick (lastIndex S)*D):=by
    unfold extended
    rw [Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc R,
      ← Matrix.mul_assoc R,← Matrix.mul_assoc R,
      show R*(pick (shortRow d a g)).transpose=1 from pick_cancel _ (short_inj d a g),
      Matrix.one_mul,Matrix.mul_assoc]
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
