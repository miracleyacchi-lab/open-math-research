import FactorProjection
import FullRoute
import FourierRepair


/-! Isolate precisely the left interpolation and right rank conditions
of the paper. The input and output variables here are ordinary matrices. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank OrderedPathWitness
  PolynomialRightChart RegularRightChart ActualGenericCompletion ProjectedOwners
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 7800
variable {d a g b e w:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

def model (d:ℕ) (z:ℂ) (M:Matrix (Fin g) (Fin a) ℂ) :
    Matrix (Output (OrderedPathWitness.balanced d a g))
      (Input (OrderedPathWitness.balanced d a g)) ℂ :=
  fun o i => if o.2.val=d then z^(3*i.2.val) *
    Sum.elim (fun _ => 0) (fun u => Sum.elim (M u) (fun _ => 0) i.1) o.1 else 0

theorem model_cross (d:ℕ) (z:ℂ) (M:Matrix (Fin g) (Fin a) ℂ) :
    CrossLaw (model d z M) z := by
  intro o i l k
  by_cases hl:l.val=d <;> simp [model,shortOut,longIn,hl]

theorem model_factor (d:ℕ) (z:ℂ) (M:Matrix (Fin g) (Fin a) ℂ) :
    leftFactor z (model d z M) = M := by
  ext o i
  unfold leftFactor
  rw [Finset.sum_eq_single 0]
  · simp [model,shortOut,longIn]
  · intro t _ ht
    have hu:t.val≠0:=fun h => ht (Fin.ext h)
    have hj:d-t.val≠d:=by omega
    simp [model,shortOut,hj]
  · simp

def response (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) : Matrix (Fin a) (Fin e) ℂ →ₗ[ℂ] (Fin g × Fin b → ℂ) where
  toFun Z q:= ∑ i,(M i*Z*rightFactor (lam i) (actualPoleMoment T p (lam i))) q.1 q.2
  map_add' X Y:=by
    funext q
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' t X:=by
    funext q
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Finset.smul_sum,Pi.smul_apply,
      RingHom.id_apply]

theorem model_response (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) (hp:MvPolynomial.eval p (jointRegular T lam)≠0) :
    (screened S T (fun i => model d (lam i) (M i)) lam (screen d a g b e) p).comp
      (coords d a g b e).toLinearMap = response lam M p := by
  apply LinearMap.ext
  intro Z
  funext q
  rcases q with ⟨o,u⟩
  rw [LinearMap.comp_apply]
  change screened S T (fun i => model d (lam i) (M i)) lam (screen d a g b e) p (coords d a g b e Z) (o,u) = _
  rw [projected_joint (fun i => model d (lam i) (M i)) lam p hp
    (fun i => model_cross d (lam i) (M i)) Z o u]
  simp only [model_factor]
  rfl

theorem actual_response (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) (hp:MvPolynomial.eval p (jointRegular T lam)≠0)
    (x:Index S 1→ℂ) (α:Index S 1→(Fin a ⊕ Fin g)→ℂ)
    (V:Matrix (Index S 1) (Index S 1) ℂ) (F:Reader S)
    (hn:∀ n,x n≠0) (hv:V*evaluation S 1 x α=1) (hf:Fixed S F)
    (k:Fin w→Index S 1→ℂ) (hk:∀ i,∃ v,∀ n,k i n*(x n-lam i)=v)
    (hm:∀ i,leftFactor (lam i) ((F*V)*diagonal (k i)*columns S 1 x α) = M i)
    (X:Residual S T) :
    detect d a g b e (∑ i,((F*V)*diagonal (k i)*columns S 1 x α)*X.val*
      actualPoleMoment T p (lam i)) =
    screened S T (fun i => model d (lam i) (M i)) lam (screen d a g b e) p X := by
  obtain ⟨Z,rfl⟩ := (coords d a g b e).surjective X
  rw [show screened S T _ lam (screen d a g b e) p (coords d a g b e Z) = response lam M p Z from
    DFunLike.congr_fun (model_response lam M p hp) Z]
  rw [map_sum]
  funext q
  rw [Finset.sum_apply]
  change _ = ∑ i,(M i * Z * rightFactor (lam i) (actualPoleMoment T p (lam i))) q.1 q.2
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨v,hv'⟩:=hk i
  have hL:=prescribed_left x α V F hn hv hf (lam i) v (k i) hv'
  have hR:=prescribed_right p (lam i) (((joint_iff T lam p).mp hp).2 i)
  rw [← hm i]
  exact factor _ _ _ hL hR Z q.1 q.2
#print axioms model_response
#print axioms actual_response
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

def Fits (j:ℕ) (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) : Prop :=
  ∃ (idx:Nodes T ⊕ Fin j ≃ Index S 1) (x:Index S 1→ℂ) (k:Fin w→Index S 1→ℂ),
    Function.Injective x ∧ (∀ n,x n≠0) ∧ (∀ o,x (idx (.inl o))=node T p o) ∧
    (∀ i,∃ v,∀ n,k i n*(x n-lam i)=v) ∧
    ∃ Q : MvPolynomial (Index S 1 × (Fin a ⊕ Fin g)) ℂ,Q≠0 ∧ ∀ y,MvPolynomial.eval y Q≠0 →
      ∃ (α:Index S 1→(Fin a ⊕ Fin g)→ℂ) (V:Matrix (Index S 1) (Index S 1) ℂ) (F:Reader S),
        (∀ o i,α (idx (.inl o)) i=y (idx (.inl o),i)) ∧
        V*evaluation S 1 x α=1 ∧ Fixed S F ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=2*Fintype.card (Output S) ∧
        ∀ i,leftFactor (lam i) ((F*V)*diagonal (k i)*columns S 1 x α) = M i

theorem chord (x y z a b:ℂ) (hy:y≠z) (hxy:x≠y) (he:a*(x-z)=b*(y-z)) :
    (a-b)/(x-y)= -(a*(y-z)⁻¹) := by
  field_simp [sub_ne_zero.mpr hy,sub_ne_zero.mpr hxy]
  linear_combination he

theorem realize_of_fits (j:ℕ) (lam : Fin w→ℂ) (M : Fin w→Matrix (Fin g) (Fin a) ℂ)
    (p:Param T→ℂ) (hp:MvPolynomial.eval p (jointRegular T lam)≠0)
    (h:Fits j lam M p) :
    Realize S T (fun i => model d (lam i) (M i)) lam (screen d a g b e) (detect d a g b e)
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

def Factors (d a g b e q p:ℕ) : Prop :=
  let t:=OrderedPathWitness.balanced d b e
  ∃ (w:ℕ) (lam:Fin w→ℂ) (M:Fin w→Matrix (Fin g) (Fin a) ℂ),
    (∀ u,MvPolynomial.eval u (jointRegular t lam)≠0 → Fits (q-p) lam M u) ∧
    ∃ u,MvPolynomial.eval u (jointRegular t lam)≠0 ∧
      a*e≤Module.finrank ℂ (LinearMap.range (response lam M u))+p

theorem chart_of_factors (q p:ℕ) (h:Factors d a g b e q p) : Chart d a g b e q p := by
  obtain ⟨m,lam,M,hl,u,hu,hr⟩:=h
  refine ⟨m,fun i => model d (lam i) (M i),lam,fun v hv =>
    realize_of_fits (q-p) lam M v hv (hl v hv),u,hu,?_⟩
  rw [model_response lam M u hu]
  exact hr
#print axioms realize_of_fits
#print axioms chart_of_factors
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! In the extra-label branch, the shared-pole paper's numerical split
implies the two-Fourier gate for every common floor. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open FourierMatching

theorem extra_rank (d A G B D : ℕ) (hg : 0 < G) (h : 4*G ≤ 3*A)
    (hb : D < B) : repaired A B G D (3*d+4) := by
  let u := A-G
  let C := B-D
  apply repair_rank (u:=u) (C:=C) (by omega) (by omega) (by omega) (by omega)
  have hu : A ≤ 4*u := by omega
  rcases le_total (A*C) (u*B) with hr|hr
  · refine Or.inl ⟨hr,?_⟩
    have := Nat.mul_le_mul_right u (show 4 ≤ 3*d+4 by omega)
    omega
  · refine Or.inr ⟨hr,?_⟩
    have hi : B ≤ 4*C := by
      apply le_of_mul_le_mul_left _ (show 0 < A by omega)
      nlinarith only [hr,Nat.mul_le_mul_right B hu]
    have := Nat.mul_le_mul_right C (show 4 ≤ 3*d+4 by omega)
    omega
#print axioms extra_rank
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! The high-group donor at i has a single nonzero input column.
All nonzero factors depending on (i,l) are absorbed by a change of
source coordinates, before any rank comparison. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank OrderedPathWitness
  PolynomialRightChart RegularRightChart ActualGenericCompletion FourierMatching
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 7400
variable {d a g b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def oneColumn (M:Matrix (Fin g) (Fin a) ℂ) (i:Fin a) : Matrix (Fin g) (Fin a) ℂ :=
  fun o j => if i=j then M o i else 0

theorem isolate (M:Matrix (Fin g) (Fin a) ℂ) (i:Fin a)
    (X:Matrix (Fin a) (Fin e) ℂ) (o:Fin g) (l:Fin e) :
    (oneColumn M i*X) o l = M o i*X i l := by
  simp [Matrix.mul_apply,oneColumn]

theorem column_action (lam:Fin a→ℂ) (M:Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (W:Fin a→Fin b→ℂ)
    (c:Fin a→Fin e→ℂ) (p:Param T→ℂ)
    (he:∀ i l j,rightFactor (lam i) (actualPoleMoment T p (lam i)) l j =
      R j l * c i l / W i j)
    (X:Matrix (Fin a) (Fin e) ℂ) :
    response lam (oneColumn M) p X =
      phi M R W *ᵥ (fun u => c u.1 u.2 * X u.1 u.2) := by
  funext q
  change ∑ i, (oneColumn M i * X * rightFactor (lam i)
    (actualPoleMoment T p (lam i))) q.1 q.2 = _
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [isolate,he]
  simp only [phi,div_eq_mul_inv]
  ring

theorem column_rank (lam:Fin a→ℂ) (M:Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (W:Fin a→Fin b→ℂ)
    (c:Fin a→Fin e→ℂ) (p:Param T→ℂ) (hc:∀ i l,c i l≠0)
    (he:∀ i l j,rightFactor (lam i) (actualPoleMoment T p (lam i)) l j =
      R j l * c i l / W i j) :
    Module.finrank ℂ (LinearMap.range (response lam (oneColumn M) p)) =
      (phi M R W).rank := by
  have eq : LinearMap.range (response lam (oneColumn M) p) =
      LinearMap.range (phi M R W).mulVecLin := by
    ext v
    constructor
    · rintro ⟨X,rfl⟩
      exact ⟨_,(column_action lam M R W c p he X).symm⟩
    · rintro ⟨y,rfl⟩
      refine ⟨Matrix.of fun i l => y (i,l) / c i l,?_⟩
      rw [column_action lam M R W c p he]
      change _ = phi M R W *ᵥ y
      apply congrArg (phi M R W *ᵥ ·)
      funext x
      exact mul_div_cancel₀ _ (hc x.1 x.2)
  rw [eq]
  rfl
#print axioms column_rank
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! The leading interpolation coefficient at a pinned donor is nonzero.
Deleting the last node leaves an invertible Vandermonde matrix. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5800

theorem last_nonzero {m:ℕ} (z v:Fin (m+1)→ℂ)
    (hz:Function.Injective z)
    (h:∀ j:Fin (m+1), (∑ i,v i*z i^j.val) = if Fin.last m=j then 1 else 0) :
    v (Fin.last m) ≠ 0 := by
  intro he
  let y : Fin m→ℂ := fun i => z i.castSucc
  let w : Fin m→ℂ := fun i => v i.castSucc
  have hy:Function.Injective y:=fun i j e => Fin.castSucc_injective _ (hz e)
  have hw:w ᵥ* Matrix.vandermonde y = 0 := by
    funext j
    change ∑ i,w i * Matrix.vandermonde y i j = 0
    simp only [Matrix.vandermonde_apply]
    have e:=h j.castSucc
    rw [Fin.sum_univ_castSucc,he,zero_mul,add_zero,if_neg (Fin.castSucc_ne_last j).symm] at e
    exact e
  have h0:w=0:=Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hy) hw
  have ht:=h (Fin.last m)
  rw [Fin.sum_univ_castSucc,he,zero_mul,add_zero,if_pos rfl] at ht
  have hzero : ∀ i:Fin m,v i.castSucc=0 := fun i => congrFun h0 i
  simp [hzero] at ht

variable {G:Type} [Fintype G] [DecidableEq G]
theorem donor_nonzero (s:G→ℕ) (x:Index s 1→ℂ)
    (hx:Function.Injective x) (V:Matrix (Index s 1) (Index s 1) ℂ)
    (hv:V*evaluation s 1 x (supportWeights s 1 (Equiv.refl _))=1) (g:G) :
    V (lastIndex s g) (lastIndex s g) ≠ 0 := by
  let m:=3*s g+1
  let n : Fin (m+1)→Index s 1 := fun i => ⟨g,i⟩
  let v : Fin (m+1)→ℂ:=fun i => V (lastIndex s g) (n i)*(x (n i))⁻¹
  have hi:Function.Injective n := fun i j he => Fin.ext
    (congrArg (fun t:Index s 1 => t.2.val) he)
  have he (j:Fin (m+1)) :
      (∑ i, v i * (x (n i))^j.val) = if Fin.last m=j then 1 else 0 := by
    have h:=congrArg (fun M:Matrix (Index s 1) (Index s 1) ℂ =>
      M (lastIndex s g) (n j)) hv
    change (V * evaluation s 1 x (supportWeights s 1 (Equiv.refl _))) (lastIndex s g) (n j) =
      (1:Matrix (Index s 1) (Index s 1) ℂ) (lastIndex s g) (n j) at h
    rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single g,Matrix.one_apply] at h
    · rw [show lastIndex s g = n (Fin.last m) by rfl] at h
      simp only [hi.eq_iff] at h
      simp only [v,n,evaluation,supportWeights,Equiv.refl_apply,if_true,one_mul,
        mul_assoc] at h ⊢
      exact h
    · intro t _ ht
      simp [evaluation,supportWeights,n,ht]
    · simp
  have hn:=last_nonzero (fun i => x (n i)) v (hx.comp hi) he
  exact left_ne_zero_of_mul hn
#print axioms donor_nonzero
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart ProjectedOwners
  OrderedPathWitness ActualSupportRank PolynomialRightChart RegularRightChart
  ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

def donor (d : ℕ) {a g : ℕ} (i:Fin a) : Index (OrderedPathWitness.balanced d a g) 1 :=
  lastIndex _ (.inl i)
variable {d a g b e:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

def pointMass (d:ℕ) {a g:ℕ} (i:Fin a)
    (n:Index (OrderedPathWitness.balanced d a g) 1) : ℂ := if n=donor d i then 1 else 0

theorem mass_relation (x:Index S 1→ℂ) (i:Fin a) (z:ℂ) (hz:x (donor d i)=z)
    (n:Index S 1) : pointMass d i n*(x n-z)=0 := by
  by_cases he:n=donor d i
  · rw [he,hz,sub_self,mul_zero]
  · simp [pointMass,he]

theorem mass_entry (x:Index S 1→ℂ) (hn:∀ n,x n≠0)
    (α:Index S 1→(Fin a ⊕ Fin g)→ℂ) (P:Matrix (Output S) (Index S 1) ℂ)
    (i:Fin a) (hp:∀ j:Fin a,α (donor d i) (.inl j) = if i=j then 1 else 0)
    (o:Output S) (j:Fin a) :
    (P*(diagonal (pointMass (g:=g) d i):Matrix (Index S 1) (Index S 1) ℂ)*columns S 1 x α) o (longIn d j 0) =
      if i=j then P o (donor d i) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (donor d i)]
  · rw [Matrix.mul_diagonal]
    change P o (donor d i)*pointMass d i (donor d i) *
      (α (donor d i) (.inl j)*(x (donor d i))⁻¹*x (donor d i)^1) = _
    rw [hp,pow_one,mul_assoc (if i=j then (1:ℂ) else 0),inv_mul_cancel₀ (hn _)]
    by_cases he:i=j <;> simp [he,pointMass]
  · intro n _ hn'
    simp [Matrix.mul_diagonal,pointMass,hn']
  · simp

theorem mass_factor (x:Index S 1→ℂ) (hn:∀ n,x n≠0)
    (α:Index S 1→(Fin a ⊕ Fin g)→ℂ) (P:Matrix (Output S) (Index S 1) ℂ)
    (M:Matrix (Fin g) (Fin a) ℂ) (i:Fin a)
    (hp:∀ j:Fin a,α (donor d i) (.inl j) = if i=j then 1 else 0)
    (hr:∀ o:Fin g,∀ l:Fin (d+1),P (shortOut d o l) (donor d i) =
       if l.val=d then M o i else 0) (z:ℂ) :
    leftFactor z (P*(diagonal (pointMass (g:=g) d i):Matrix (Index S 1) (Index S 1) ℂ)*columns S 1 x α) = oneColumn M i := by
  ext o j
  rw [leftFactor,Finset.sum_eq_single 0]
  · rw [mass_entry x hn α P i hp,hr]
    simp [oneColumn]
  · intro l _ hl
    have hu:l.val≠0:=fun h => hl (Fin.ext h)
    have he:d-l.val≠d:=by omega
    rw [mass_entry x hn α P i hp,hr]
    simp [he]
  · simp

#print axioms mass_relation
#print axioms mass_factor
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! The extra labels occupy the high terminal nodes. Only the high
terminal columns of the short output rows are allowed to vary. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart ProjectedOwners
  OrderedPathWitness MvPolynomial
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

def pick {U V R:Type} [DecidableEq V] [Zero R] [One R] (f:U→V) :
    Matrix U V R := fun i j => if f i=j then 1 else 0

theorem pick_mul {U V W R:Type} [DecidableEq V] [Fintype V] [Semiring R]
    (f:U→V) (A:Matrix V W R) : (pick f:Matrix U V R) * A = A.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply,pick]

theorem pick_cancel {U V R:Type} [DecidableEq U] [DecidableEq V] [Fintype V] [Semiring R]
    (f:U→V) (hf:Function.Injective f) : (pick f:Matrix U V R)*(pick f:Matrix U V R).transpose=1 := by
  rw [pick_mul]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.transpose_apply,id_eq,pick,hf.eq_iff,
    Matrix.one_apply,eq_comm]

theorem pick_eval {U V P:Type} [DecidableEq V] (f:U→V) (y:P→ℂ) :
    (pick f).map (eval y) = pick f := by
  ext i j
  by_cases he:f i=j <;> simp [pick,he]

variable {d a g:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "P" => Index S 1 × (Fin a ⊕ Fin g)
local notation "T" => Fin g × Fin (d+1)

def shortRow (d a g:ℕ) (u:Fin g × Fin (d+1)) :
    Output (OrderedPathWitness.balanced d a g) := shortOut d u.1 u.2

theorem short_inj (d a g:ℕ) : Function.Injective (shortRow d a g) := by
  rintro ⟨o,i⟩ ⟨p,j⟩ he
  have ho:o=p:=Sum.inr.inj (congrArg Sigma.fst he)
  have hi:i=j:=Fin.ext (congrArg (fun n:Output (OrderedPathWitness.balanced d a g) => n.2.val) he)
  exact Prod.ext ho hi

def pinned (d:ℕ) {a g:ℕ} (n:Index (OrderedPathWitness.balanced d a g) 1) : Prop :=
  ∃ i:Fin a,n=donor d i
open scoped Classical in
def pinWeights (y:P→ℂ) (n:Index S 1) (u:Fin a ⊕ Fin g) : ℂ :=
  if pinned d n then (if n.1=u then 1 else 0) else y (n,u)
open scoped Classical in
def pinEval (x:Index S 1→ℂ) : Matrix (Index S 1) (Index S 1) (MvPolynomial P ℂ) :=
  fun i j => (if pinned d i then C (if i.1=j.1 then 1 else 0) else X (i,j.1)) *
      C ((x i)⁻¹*(x i)^j.2.val)

theorem pin_eval (x:Index S 1→ℂ) (y:P→ℂ) :
    (pinEval x).map (eval y)=evaluation S 1 x (pinWeights y) := by
  classical
  ext i j
  by_cases h:pinned d i <;> by_cases h₁:i.1=j.1 <;> simp [pinEval,pinWeights,h,h₁,evaluation,mul_assoc]

theorem pinned_donor (y:P→ℂ) (i j:Fin a) :
    pinWeights y (donor d i) (.inl j) = if i=j then 1 else 0 := by
  classical
  have h:pinned d (donor (g:=g) d i):=⟨i,rfl⟩
  rw [pinWeights,if_pos h]
  simp [donor,lastIndex]

theorem donor_not_row (i:Fin a) (o:Output S) : donor d i ≠ rowIndex S 1 o := by
  intro he
  have h:3*S (.inl i)+1=3*o.2.val := congrArg (fun n:Index S 1 => n.2.val) he
  omega

theorem keep_fixed (F:Reader S)
    (hf:∀ o n,(∀ i:Fin a,donor d i≠n) → F o n=pick (rowIndex S 1) o n) :
    Fixed S F := by
  have hr (o t:Output S) : F o (rowIndex S 1 t) = if o=t then 1 else 0 := by
    rw [hf _ _ (fun i => donor_not_row i t),pick]
    simp only [(row_injective S 1).eq_iff]
  refine ⟨?_,?_,fun o i => hr o (low S i),fun o i => hr o (high S i)⟩
  · intro o t
    rw [hf,pick,if_neg (row_ne_col S 1 o t)]
    intro i he
    have h:3*S (.inl i)+1=3*t.2.val+1:=congrArg (fun n:Index S 1 => n.2.val) he
    have hg:Sum.inl i=t.1:=congrArg Sigma.fst he
    rw [hg] at h
    have := t.2.isLt
    omega
  · intro o t
    rw [hf,pick,if_neg (row_ne_one S 1 o t)]
    intro i he
    have h:3*S (.inl i)+1=3*t.2.val+2:=congrArg (fun n:Index S 1 => n.2.val) he
    omega
#print axioms keep_fixed
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! Specialize the existing polynomial prescription to the high
terminal columns. The stack minor is nonzero on the disjoint chart
for every target matrix, since the correction is block triangular. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LeftStackedRank EvaluationChart ProjectedOwners
  OrderedPathWitness MvPolynomial LeftRankOpen
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
variable {d a g:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "P" => Index S 1 × (Fin a ⊕ Fin g)
local notation "Y" => MvPolynomial P ℂ
local notation "T" => Fin g × Fin (d+1)

theorem sparse_off (x:Index S 1→ℂ) (V:Matrix (Index S 1) (Index S 1) ℂ)
    (hv:V*evaluation S 1 x (supportWeights S 1 (Equiv.refl _))=1)
    (i j:Fin a) (h:i≠j) : V (donor d i) (donor d j)=0 := by
  let c : Index S 1→Bool := fun n => decide (n.1=Sum.inl i)
  apply inverse_preserves_blocks _ _ hv c _ _ _
  · simp [c,donor,lastIndex,Ne.symm h]
  · intro u v hc
    have hn:u.1≠v.1 := by
      intro he
      exact hc (by simp only [c,he])
    simp [evaluation,supportWeights,hn]

theorem prescribed_terminal (x:Index S 1→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (N:Matrix T (Fin a) ℂ) :
    ∃ Q:Y,Q≠0 ∧ ∀ y:P→ℂ,eval y Q≠0 →
      ∃ (V:Matrix (Index S 1) (Index S 1) ℂ) (F:Reader S),
        V*evaluation S 1 x (pinWeights y)=1 ∧ Fixed S F ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=2*Fintype.card (Output S) ∧
        ∀ o i,(F*V) (shortRow d a g o) (donor d i)=N o i := by
  classical
  let E:=pinEval x
  let A:Matrix (Output S) (Index S 1) Y:=pick (rowIndex S 1)
  let L:Matrix T (Output S) Y:=pick (shortRow d a g)
  let H:Matrix (Fin a) (Index S 1) Y:=pick (donor d)
  let W:=E.adjugate.submatrix id (donor (g:=g) (a:=a) d)
  let M:Matrix T (Fin a) Y:=N.map C
  let y₀:P→ℂ:=fun t => if t.1.1=t.2 then 1 else 0
  let K:=H*W
  have hL:L*L.transpose=1:=pick_cancel _ (short_inj d a g)
  obtain ⟨V₀,hV₀⟩:=support_left_inverse S 1 (Equiv.refl _) x hx hn
  have hy:pinWeights y₀=supportWeights S 1 (Equiv.refl _) := by
    funext n i
    by_cases h:pinned d n <;> by_cases h₁:n.1=i <;> simp [pinWeights,y₀,h,h₁,supportWeights]
  have hE:V₀*E.map (eval y₀)=1:=by rw [show E=pinEval x from rfl,pin_eval,hy];exact hV₀
  have hd:eval y₀ E.det≠0:=by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hE
  have hW (y:P→ℂ) (V:Matrix (Index S 1) (Index S 1) ℂ) (hv:V*E.map (eval y)=1) :
      W.map (eval y)=eval y E.det • V.submatrix id (donor d) := by
    have hadj:E.adjugate.map (eval y)=eval y E.det • V:=by
      have hm:=(eval y).map_adjugate E
      simp only [RingHom.mapMatrix_apply] at hm
      rw [hm,RingHom.map_det,RingHom.mapMatrix_apply]
      have hEV:=mul_eq_one_comm.mp hv
      calc
        _ = (E.map (eval y)).adjugate*(E.map (eval y)*V):=by rw [hEV,Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    exact congrArg (fun B:Matrix (Index S 1) (Index S 1) ℂ => B.submatrix id (donor d)) hadj
  have hk:eval y₀ K.det≠0:=by
    have he:K.map (eval y₀)=diagonal (fun i:Fin a => eval y₀ E.det * V₀ (donor d i) (donor d i)):=by
      unfold K H
      rw [Matrix.map_mul,pick_eval,pick_mul,hW y₀ V₀ hE]
      ext i j
      by_cases h:i=j
      · subst j
        simp
      · simp [h,sparse_off x V₀ hV₀ i j h]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,he,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero hd (donor_nonzero S x hx V₀ hV₀ (.inl i))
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
  · rw [← pin_eval];exact hv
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
    exact mul_left_cancel₀ hdet he
#print axioms prescribed_terminal
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! Complete the left interpolation in the extra-label construction.
All shared rows are kept free for the diagonal tests. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector LocalPathWitness
  PolynomialRightChart ActualSupportRank ActualGenericCompletion ProjectedOwners
  RegularRightChart
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8400

theorem place {N R:Type} [Fintype N] [Fintype R] {a j:ℕ}
    (f:Fin a ↪ N) (hc:Fintype.card R+j=Fintype.card N) (ha:a≤j)
    (y:R→ℂ) (lam:Fin a→ℂ) (hy:Function.Injective y) (hn:∀ i,y i≠0)
    (hl:Function.Injective lam) (hz:∀ i,lam i≠0) (hd:∀ i o,y o≠lam i) :
    ∃ (e:R ⊕ Fin j ≃ N) (x:N→ℂ), Function.Injective x ∧ (∀ n,x n≠0) ∧
      (∀ o,x (e (.inl o))=y o) ∧ (∀ i,x (f i)=lam i) ∧
      ∀ o i,e (.inl o) ≠ f i := by
  classical
  let r:=Sum.elim lam y
  have hi:Function.Injective r:=by
    rintro (i|o) (k|t) h
    · exact congrArg Sum.inl (hl h)
    · exact (hd i t h.symm).elim
    · exact (hd k o h).elim
    · exact congrArg Sum.inr (hy h)
  have hn':∀ t,r t≠0:=by rintro (i|o);exact hz i;exact hn o
  obtain ⟨z,hz',hz₀,he⟩:=JointEvaluationChart.extend_nodes (J:=Fin (j-a)) r hi hn'
  obtain ⟨u,hu⟩:=TriangularLeftChart.extend_share (J:=R ⊕ Fin (j-a)) f (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega)
  let v:=((Equiv.sumAssoc (Fin a) R (Fin (j-a))).trans u)
  let x:=z ∘ v.symm
  let w:R ↪ N:=⟨fun o => v (.inl (.inr o)),fun _ _ h =>
    Sum.inr.inj (Sum.inl.inj (v.injective h))⟩
  obtain ⟨e,he'⟩:=TriangularLeftChart.extend_share (J:=Fin j) w (by rw [Fintype.card_fin];exact hc)
  have hu' (i:Fin a):v (.inl (.inl i))=f i:=hu i
  refine ⟨e,x,hz'.comp v.symm.injective,fun _ => hz₀ _,?_,?_,?_⟩
  · intro o
    rw [he']
    change z (v.symm (v (.inl (.inr o))))=_
    rw [v.symm_apply_apply,he]
    rfl
  · intro i
    rw [← hu']
    change z (v.symm (v (.inl (.inl i))))=_
    rw [v.symm_apply_apply,he]
    rfl
  · intro o i
    rw [he',← hu']
    exact fun h => Sum.inr_ne_inl (Sum.inl.inj (v.injective h))

variable {d a g b e:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

theorem extra_left (q p:ℕ) (ha:a≤q-p) (ha':0<a)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hp:p=3*((d+1)*b+d*e)+(b+e)) (lam:Fin a→ℂ)
    (hl:Function.Injective lam) (hz:∀ i,lam i≠0)
    (M:Matrix (Fin g) (Fin a) ℂ) (u:Param T→ℂ)
    (hu:MvPolynomial.eval u (jointRegular T lam)≠0) :
    Fits (q-p) lam (oneColumn M) u := by
  classical
  have hq':Fintype.card (Index S 1)=q:=by
    simp only [index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp':Fintype.card (Index T 0)=p:=by
    simp only [index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,Nat.add_zero,one_mul]
    exact hp.symm
  have hi:Function.Injective (donor (a:=a) (g:=g) d) :=
    fun _ _ h => Sum.inl.inj (congrArg Sigma.fst h)
  obtain ⟨hreg,hpol⟩:=(joint_iff T lam u).mp hu
  obtain ⟨hn,hy,_⟩:=(regular_iff T u).mp hreg
  have hd:=fun i => ((regularPole_iff T u (lam i)).mp (hpol i)).2
  obtain ⟨idx,x,hx,hnx,hxy,hxl,hskip⟩ := place (j:=q-p) ⟨_,hi⟩
    (by change Fintype.card (Index T 0)+_= _;omega) ha (node T u) lam hy hn hl hz hd
  let N:Matrix (Fin g × Fin (d+1)) (Fin a) ℂ :=
    fun t i => if t.2.val=d then M t.1 i else 0
  obtain ⟨Q,hQ,hopen⟩:=prescribed_terminal x hx hnx N
  refine ⟨idx,x,pointMass d,hx,hnx,hxy,fun i => ⟨0,mass_relation x i (lam i) (hxl i)⟩,Q,hQ,?_⟩
  intro y hyv
  obtain ⟨V,F,hv,hf,hr,he⟩:=hopen y hyv
  refine ⟨pinWeights y,V,F,?_,hv,hf,hr,?_⟩
  · intro o t
    have hs:¬pinned d (idx (.inl o)):=fun ⟨i,h⟩ => hskip o i h
    rw [pinWeights,if_neg hs]
  · intro i
    exact mass_factor x hnx (pinWeights y) (F*V) M i (pinned_donor y i)
      (fun o l => he (o,l) i) (lam i)
#print axioms extra_left
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! At an actual right pole subtract the degree <3d+4 interpolant on
the high nodes. Every cross entry of the polynomial correction vanishes
by the left-inverse equations. No assumption on the low weights is needed. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion TriangularPoleInterpolation
noncomputable section
set_option maxHeartbeats 5100000
set_option maxRecDepth 7800
variable {d b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def highSite (d:ℕ) {b e:ℕ} (j:Fin b) (k:Fin (3*d+4)) :
    Nodes (OrderedPathWitness.balanced d b e) :=
  ⟨.inl j,⟨k.val,by change k.val<3*(d+1)+1+0;omega⟩⟩

theorem cross_vanish (p:Param T→ℂ)
    (hp:MvPolynomial.eval p (regularPoly T)≠0)
    (l:Fin e) (u:Fin (d+1)) (j:Fin b) (f:Polynomial ℂ) (hf:f.natDegree+1≤3*d+4) :
    let x:=node T p
    let A:=weight T p
    let V:=canonicalInverse T p
    let r:=rowIndex T 0 (shortOut d l u)
    ∑ n,V r n * (A n (.inl j)*(x n)⁻¹) * f.eval (x n) = 0 := by
  dsimp only
  let r:=rowIndex T 0 (shortOut d l u)
  let V:=canonicalInverse T p
  let x:=node T p
  let A:=weight T p
  have hv:V*evaluation T 0 x A=1:=canonical_left_inverse T p hp
  simp_rw [← eval_fin_le _ f hf,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have hne:r≠highSite d j k:=by
    intro he
    exact Sum.inr_ne_inl (congrArg Sigma.fst he)
  have hz:(V*evaluation T 0 x A) r (highSite d j k) = 0 := by
    rw [hv,Matrix.one_apply,if_neg hne]
  rw [← mul_zero (f.coeff k.val),← hz,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  change V r n*(A n (.inl j)*(x n)⁻¹)*(f.coeff k.val*x n^k.val) =
    f.coeff k.val*(V r n*(A n (.inl j)*(x n)⁻¹*x n^k.val))
  ring

theorem right_remainder (p:Param T→ℂ) (z:ℂ)
    (hp:MvPolynomial.eval p (regularPolePoly T z)≠0)
    (l:Fin e) (u:Fin (d+1)) (j:Fin b)
    (y:Fin (3*d+4)→ℂ) (hy:Function.Injective y) (hn:∀ i,y i≠z) :
    let x:=node T p
    let A:=weight T p
    let V:=canonicalInverse T p
    let r:=rowIndex T 0 (shortOut d l u)
    let f:=Lagrange.nodal Finset.univ y
    actualPoleMoment T p z (shortOut d l u) (longIn d j 0) =
      ∑ n,V r n * (A n (.inl j)*(x n)⁻¹) * (z*f.eval (x n)/((x n-z)*f.eval z)) := by
  dsimp only
  obtain ⟨hreg,hz⟩:=(regularPole_iff T p z).mp hp
  let P:=poleInterpolant y z
  have hf:P.natDegree+1≤3*d+4:=by
    have h:=pole_degree y hy z
    unfold P
    omega
  have he:=cross_vanish p hreg l u j P hf
  dsimp only at he
  rw [actualPoleMoment,Matrix.mul_apply,← sub_zero (∑ n, _ * _),← he,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [Matrix.mul_diagonal,← pole_residual (by omega) y hy z _ hn (hz n)]
  simp only [projection,columns,Matrix.submatrix_apply,evaluation,id_eq,colIndex,longIn,
    Fin.val_zero,Nat.mul_zero,Nat.zero_add,pow_one,div_eq_mul_inv,P]
  ring
#print axioms cross_vanish
#print axioms right_remainder
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion FourierMatching
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
variable {d a g b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

theorem column_chart (q p:ℕ) (ha:a≤q-p) (ha':0<a)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hp:p=3*((d+1)*b+d*e)+(b+e)) (lam:Fin a→ℂ)
    (hl:Function.Injective lam) (hz:∀ i,lam i≠0)
    (M:Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ) (W:Fin a→Fin b→ℂ)
    (c:Fin a→Fin e→ℂ) (u:Param T→ℂ)
    (hu:MvPolynomial.eval u (jointRegular T lam)≠0)
    (hc:∀ i l,c i l≠0)
    (he:∀ i l j,rightFactor (lam i) (actualPoleMoment T u (lam i)) l j =
      R j l * c i l / W i j)
    (hr:a*e ≤ (phi M R W).rank+p) : Chart d a g b e q p := by
  apply chart_of_factors
  refine ⟨a,lam,oneColumn M,extra_left q p ha ha' hq hp lam hl hz M,u,hu,?_⟩
  rw [column_rank lam M R W c u hc he]
  exact hr

def OnRight (d a g b e:ℕ) : Prop :=
  ∃ (lam:Fin a→ℂ) (M:Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ)
    (W:Fin a→Fin b→ℂ) (c:Fin a→Fin e→ℂ) (u:Param (OrderedPathWitness.balanced d b e)→ℂ),
    Function.Injective lam ∧ (∀ i,lam i≠0) ∧ MvPolynomial.eval u (jointRegular (OrderedPathWitness.balanced d b e) lam)≠0 ∧
    (∀ i l,c i l≠0) ∧
    (∀ i l j,rightFactor (lam i) (actualPoleMoment (OrderedPathWitness.balanced d b e) u (lam i)) l j =
      R j l * c i l / W i j) ∧ (phi M R W).rank=min (a*e) (g*b)

theorem extra_of_right (h:∀ d a g b e:ℕ, 0<g → 4*g≤3*a → 0<b → 0<e →
    (e<b → repaired a b g e (3*d+4)) → OnRight d a g b e) : Extra := by
  intro d a g b e q p hg hga hgap hq hp ha _ hb he _ hcap _
  obtain ⟨lam,M,R,W,c,u,hl,hz,hu,hc,hw,hr⟩:=h d a g b e hg hga hb he (extra_rank d a g b e hg hga)
  exact column_chart q p hgap ha hq hp lam hl hz M R W c u hu hc hw (by omega)
#print axioms column_chart
#print axioms extra_of_right
end
end ResearchVerification.Friedland.RectH2.CommonFloor
