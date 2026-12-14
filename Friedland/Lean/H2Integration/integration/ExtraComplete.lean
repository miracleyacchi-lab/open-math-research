import ExtraInterpolation

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion TriangularPoleInterpolation
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
variable {d b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def multiplier (p:Param T→ℂ) (w:Fin e→Nodes T) (z:ℂ) (l:Fin e) :=
  let x:=node T p (w l)
  let V:=canonicalInverse T p
  (∑ k:Fin (d+1), (-1:ℂ)^k.val * z^(3*k.rev.val) *
    V (rowIndex T 0 (shortOut d l k)) (w l)) * x⁻¹ * z / (x-z)

theorem right_entries (p:Param T→ℂ) (w:Fin e→Nodes T) (z:ℂ)
    (hp:MvPolynomial.eval p (regularPolePoly T z)≠0)
    (y:Fin b→Fin (3*d+4)→ℂ) (hy:∀ j,Function.Injective (y j))
    (hn:∀ j i,y j i≠z)
    (hs:∀ j n, weight T p n (.inl j)≠0 →
       (∃ i,node T p n=y j i) ∨ (∃ l,n=w l))
    (hv:∀ l m, l≠m → ∀ u:Fin (d+1),
       canonicalInverse T p (rowIndex T 0 (shortOut d l u)) (w m)=0)
    (l:Fin e) (j:Fin b) :
    let f:=Lagrange.nodal Finset.univ (y j)
    rightFactor z (actualPoleMoment T p z) l j =
      (weight T p (w l) (.inl j)*f.eval (node T p (w l))) * multiplier p w z l / f.eval z := by
  let f:=Lagrange.nodal Finset.univ (y j)
  let x:=node T p
  let A:=weight T p
  let V:=canonicalInverse T p
  have entry (u:Fin (d+1)) :
      actualPoleMoment T p z (shortOut d l u) (longIn d j 0) =
      V (rowIndex T 0 (shortOut d l u)) (w l) * (A (w l) (.inl j)*(x (w l))⁻¹) *
       (z*f.eval (x (w l))/((x (w l)-z)*f.eval z)):=by
    rw [right_remainder p z hp l u j (y j) (hy j) (hn j),Finset.sum_eq_single (w l)]
    · intro n _ hne
      by_cases h:weight T p n (.inl j)=0
      · simp [h]
      rcases hs j n h with ⟨i,hi⟩|⟨m,rfl⟩
      · rw [hi,Lagrange.eval_nodal_at_node (v:=y j) (Finset.mem_univ i)]
        simp
      · have hne':l≠m:=by rintro rfl; exact hne rfl
        rw [hv _ _ hne' u]
        simp
    · simp
  dsimp only
  rw [rightFactor,multiplier]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [entry]
  simp only [V,x,A,f,div_eq_mul_inv,_root_.mul_inv_rev]
  ring
#print axioms right_entries
end
end ResearchVerification.Friedland.RectH2.CommonFloor


/-! A triangular perturbation leaves the low columns of the inverse
unchanged. This proves the vanishing required in the right factor and
the actual chart regularity from the same nilpotent matrix. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion LagrangeRightChart
  DiagonalDetector EvaluationChart
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 7600
variable {d b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def Triangle (p:Param T→ℂ) : Prop :=
  ∀ n j, ((∃ i:Fin b,n.1=.inl i) ∨ (∃ l:Fin e,j=.inr l)) →
    weight T p n j = if n.1=j then 1 else 0

theorem triangular_inverse (p:Param T→ℂ)
    (hi:Function.Injective (node T p)) (hn:∀ n,node T p n≠0) (h:Triangle p) :
    MvPolynomial.eval p (regularPoly T)≠0 ∧ ∀ i (l:Fin e) (k:Node d),
      canonicalInverse T p i ⟨.inr l,k⟩=inverseChart T (node T p) i ⟨.inr l,k⟩ := by
  classical
  let x:=node T p
  let E:=evaluation T 0 x (weight T p)
  let A:=LagrangeRightChart.chart T x
  let V:=inverseChart T x
  let U:=(E-A)*V
  have hv:A*V=1:=by
    apply chart_right_inverse T x hn
    intro i j k he
    exact Fin.ext (congrArg (fun n:PolynomialRightChart.Nodes T => n.2.val) (hi he))
  have hd (n k:PolynomialRightChart.Nodes T) (hh:(∃ i:Fin b,n.1=.inl i) ∨ (∃ l:Fin e,k.1=.inr l)) :
      (E-A) n k=0 := by
    simp only [E,A,LagrangeRightChart.chart,Matrix.sub_apply,evaluation,h n k.1 hh,
      supportWeights,Equiv.refl_apply]
    by_cases he:n.1=k.1 <;> simp [he]
  have hu (n k:PolynomialRightChart.Nodes T) (hh:(∃ i:Fin b,n.1=.inl i) ∨ (∃ l:Fin e,k.1=.inr l)) :
      U n k=0:=by
    rw [show U=(E-A)*V from rfl,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases he:j.1=k.1
    · have hh':(∃ i:Fin b,n.1=.inl i) ∨ (∃ l:Fin e,j.1=.inr l):=by rw [he];exact hh
      rw [hd n j hh',zero_mul]
    · simp [V,inverseChart,he]
  have hsq:U*U=0:=by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    cases hk:k.1 with
    | inl u => rw [hu k j (.inl ⟨u,hk⟩),mul_zero]
    | inr v => rw [hu i k (.inr ⟨v,hk⟩),zero_mul]
  have he:E*V=1+U:=by rw [show U=(E-A)*V from rfl,Matrix.sub_mul,hv,add_comm (1:Matrix (PolynomialRightChart.Nodes T) (PolynomialRightChart.Nodes T) ℂ),sub_add_cancel]
  have hves:E*(V*(1-U))=1:=by
    rw [← Matrix.mul_assoc,he,Matrix.add_mul,Matrix.mul_sub U,hsq,Matrix.one_mul,Matrix.mul_one,
      sub_zero,sub_add_cancel]
  have hr:MvPolynomial.eval p (regularPoly T)≠0 :=
    (regular_iff T p).mpr ⟨hn,hi,Matrix.det_ne_zero_of_right_inverse hves⟩
  refine ⟨hr,?_⟩
  have hcan:canonicalInverse T p * E=1:=canonical_left_inverse T p hr
  have hf:canonicalInverse T p=V*(1-U):=by
    calc
      _ = canonicalInverse T p*(E*(V*(1-U))):=by rw [hves,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,hcan,Matrix.one_mul]
  intro i l k
  rw [hf,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  have hz (n:PolynomialRightChart.Nodes T):U n ⟨.inr l,k⟩=0:=hu _ _ (.inr ⟨l,rfl⟩)
  simp only [hz,mul_zero,Finset.sum_const_zero,sub_zero]
  rfl
#print axioms triangular_inverse
end
end ResearchVerification.Friedland.RectH2.CommonFloor


namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion LagrangeRightChart
  DiagonalDetector
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 7500
variable {d b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def lowSite (d:ℕ) {b e:ℕ} (l:Fin e) : PolynomialRightChart.Nodes (OrderedPathWitness.balanced d b e) :=
  ⟨.inr l,⟨0,by omega⟩⟩

def realWeights (β:Fin b→Fin e→ℂ) (n:PolynomialRightChart.Nodes T) (j:Fin b ⊕ Fin e) :=
  (if n.1=j then (1:ℂ) else 0) +
    Sum.elim (fun i => ∑ l:Fin e, if n=lowSite d l then β i l else 0) (fun _ => 0) j

def realParams (x:PolynomialRightChart.Nodes T→ℂ) (β:Fin b→Fin e→ℂ) : Param T→ℂ :=
  Sum.elim x (fun t => realWeights β t.1 t.2)

theorem real_triangle (x:PolynomialRightChart.Nodes T→ℂ) (β:Fin b→Fin e→ℂ) :
    Triangle (realParams x β) := by
  intro n j hj
  change realWeights β n j = _
  rcases hj with ⟨i,hi⟩|⟨l,rfl⟩
  · have hn (l:Fin e):n≠lowSite d l:=by
      intro h
      rw [h] at hi
      exact Sum.inr_ne_inl hi
    rcases j with j|j <;> simp [realWeights,hn]
  · simp [realWeights]

theorem at_low (x:PolynomialRightChart.Nodes T→ℂ) (β:Fin b→Fin e→ℂ) (j:Fin b) (l:Fin e) :
    weight T (realParams x β) (lowSite d l) (.inl j) = β j l := by
  have hi:Function.Injective (lowSite (b:=b) (e:=e) d):=
    fun _ _ he => Sum.inr.inj (congrArg Sigma.fst he)
  change realWeights β (lowSite d l) (.inl j)=_
  have hn:(lowSite (b:=b) d l).1≠.inl j:=Sum.inr_ne_inl
  simp [realWeights,hi.eq_iff,hn]

theorem real_support (x:PolynomialRightChart.Nodes T→ℂ) (β:Fin b→Fin e→ℂ)
    (j:Fin b) (n:PolynomialRightChart.Nodes T) (h:weight T (realParams x β) n (.inl j)≠0) :
    (∃ i,x n=x (highSite d j i)) ∨ (∃ l,n=lowSite d l) := by
  by_cases hn:∃ l,n=lowSite d l
  · exact .inr hn
  have hne (l:Fin e):n≠lowSite d l:=fun he => hn ⟨l,he⟩
  change realWeights β n (.inl j) ≠ 0 at h
  have hg:n.1=.inl j:=by
    by_contra h'
    exact h (by simp [realWeights,hne,h'])
  left
  rcases n with ⟨c,k⟩
  change c=.inl j at hg
  subst c
  have hk:k.val<3*(d+1)+1+0:=k.isLt
  exact ⟨⟨k.val,by omega⟩,rfl⟩

theorem low_unchanged (x:PolynomialRightChart.Nodes T→ℂ) (β:Fin b→Fin e→ℂ) (hi:Function.Injective x)
    (hn:∀ n,x n≠0) (l m:Fin e) (hne:l≠m) (u:Fin (d+1)) :
    canonicalInverse T (realParams x β) (rowIndex T 0 (shortOut d l u)) (lowSite d m)=0 := by
  obtain ⟨_,hv⟩:=triangular_inverse (realParams x β) hi hn (real_triangle x β)
  refine Eq.trans (hv (rowIndex T 0 (shortOut d l u)) m (0:Node d)) ?_
  exact selected_off_group T x (.inr m) (.inr l) (fun h => hne (Sum.inr.inj h.symm)) u 0
#print axioms real_support
#print axioms low_unchanged
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
  DiagonalDetector
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 7400
variable {d b e a:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def highPoly (x:Nodes T→ℂ) (j:Fin b) :=
  Lagrange.nodal Finset.univ (fun i => x (highSite d j i))

theorem high_injective (x:Nodes T→ℂ) (hi:Function.Injective x) (j:Fin b) :
    Function.Injective (fun i => x (highSite d j i)) :=
  fun _ _ he => Fin.ext (congrArg (fun n:Nodes T => n.2.val) (hi he))

theorem high_disjoint (x:Nodes T→ℂ) (hi:Function.Injective x) (j:Fin b) (l:Fin e) :
    (highPoly x j).eval (x (lowSite d l)) ≠ 0 := by
  apply Lagrange.eval_nodal_not_at_node
  intro i _ he
  exact Sum.inr_ne_inl (congrArg Sigma.fst (hi he))

def lowPoly (x:Nodes T→ℂ) (l:Fin e) : Polynomial ℂ :=
  ∑ k:Fin (d+1), Polynomial.C ((-1:ℂ)^k.val *
    LagrangeRightChart.inverseChart T x (rowIndex T 0 (shortOut d l k)) (lowSite d l)) *
    Polynomial.X^(3*k.rev.val)

theorem low_eval (x:Nodes T→ℂ) (l:Fin e) (z:ℂ) :
    (lowPoly x l).eval z =
      ∑ k:Fin (d+1),(-1:ℂ)^k.val * z^(3*k.rev.val) *
        LagrangeRightChart.inverseChart T x (rowIndex T 0 (shortOut d l k)) (lowSite d l) := by
  rw [lowPoly,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  ring

theorem low_nonzero (x:Nodes T→ℂ) (hi:Function.Injective x) (hn:∀ i,x i≠0)
    (l:Fin e) : lowPoly x l≠0 := by
  let y:Node d→ℂ:=LagrangeRightChart.groupNodes T x (.inr l)
  have hy:Function.Injective y:= fun _ _ h => Fin.ext (congrArg (fun n:Nodes T => n.2.val) (hi h))
  let L:=Lagrange.basis Finset.univ y 0
  have hd:L.natDegree=3*d:=by
    have h:=Lagrange.natDegree_basis hy.injOn (Finset.mem_univ (0:Node d))
    simpa [L] using h
  have hv:L.eval (y 0)=1:=Lagrange.eval_basis_self hy.injOn (Finset.mem_univ _)
  have hL:L≠0:=by intro h;rw [h,Polynomial.eval_zero] at hv;exact zero_ne_one hv
  have hc:L.coeff (3*d)≠0:=by rw [← hd];exact Polynomial.leadingCoeff_ne_zero.mpr hL
  have hg:LagrangeRightChart.inverseChart T x (rowIndex T 0 (shortOut d l (Fin.last d)))
      (lowSite d l)≠0:=by
    have he:=LagrangeRightChart.selected_lagrange T x (.inr l) 0 (Fin.last d)
    exact ne_of_eq_of_ne he (mul_ne_zero (hn _) hc)
  intro h
  have he:=low_eval x l 0
  rw [h,Polynomial.eval_zero,Finset.sum_eq_single (Fin.last d)] at he
  · rw [Fin.rev_last,Fin.val_zero,Nat.mul_zero,pow_zero,mul_one] at he
    exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ)≠0)) hg he.symm
  · intro k _ hk
    have h₁:k.val≠d:=fun h => hk (Fin.ext h)
    have h₂:3*k.rev.val≠0:=by rw [Fin.val_rev];omega
    rw [zero_pow h₂,mul_zero,zero_mul]
  · simp

theorem realize_right (x:Nodes T→ℂ) (hi:Function.Injective x) (hn:∀ n,x n≠0)
    (lam:Fin a→ℂ) (hz:∀ i,lam i≠0) (ha:∀ i n,x n≠lam i)
    (hl:∀ i l,(lowPoly x l).eval (lam i)≠0)
    (R:Matrix (Fin b) (Fin e) ℂ) :
    ∃ (p:Param T→ℂ) (c:Fin a→Fin e→ℂ),
      MvPolynomial.eval p (jointRegular T lam)≠0 ∧ (∀ i l,c i l≠0) ∧
      ∀ i l j,rightFactor (lam i) (actualPoleMoment T p (lam i)) l j =
        R j l * c i l / (highPoly x j).eval (lam i) := by
  let β:=fun j l => R j l / (highPoly x j).eval (x (lowSite d l))
  let p:=realParams x β
  obtain ⟨hr,hv⟩:=triangular_inverse p hi hn (real_triangle x β)
  have hp (i:Fin a):MvPolynomial.eval p (regularPolePoly T (lam i))≠0:=
    (regularPole_iff T p (lam i)).mpr ⟨hr,ha i⟩
  refine ⟨p,fun i => multiplier p (lowSite d) (lam i),(joint_iff T lam p).mpr ⟨hr,hp⟩,?_,?_⟩
  · intro i l
    have he:multiplier p (lowSite d) (lam i) l =
        (lowPoly x l).eval (lam i)*(x (lowSite d l))⁻¹*lam i/(x (lowSite d l)-lam i):=by
      rw [low_eval,multiplier]
      have hu (k:Fin (d+1)):canonicalInverse T p (rowIndex T 0 (shortOut d l k)) (lowSite d l) =
          LagrangeRightChart.inverseChart T x (rowIndex T 0 (shortOut d l k)) (lowSite d l):=
        hv _ l 0
      simp only [hu]
      rfl
    change multiplier p (lowSite d) (lam i) l≠0
    rw [he]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hl i l) (inv_ne_zero (hn _))) (hz i))
      (sub_ne_zero.mpr (ha i _))
  · intro i l j
    have hg:weight T p (lowSite d l) (.inl j)*(highPoly x j).eval (x (lowSite d l))=R j l:=by
      rw [show p=realParams x β from rfl,at_low]
      exact div_mul_cancel₀ _ (high_disjoint x hi j l)
    have he:=right_entries p (lowSite d) (lam i) (hp i) (fun j t => x (highSite d j t))
       (high_injective x hi) (fun _ _ => ha i _) (real_support x β)
       (low_unchanged x β hi hn) l j
    exact he.trans (congrArg (fun y:ℂ => y * multiplier p (lowSite d) (lam i) l /
      (highPoly x j).eval (lam i)) hg)
#print axioms low_nonzero
#print axioms realize_right
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix Polynomial FourierMatching Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6600

theorem polynomial_roots (m:ℕ) (v:ℕ→ℂ) (hv:v m=1) :
    ∃ y:Fin m→ℂ,∀ z:ℂ,(Lagrange.nodal Finset.univ y).eval z=poly v m z := by
  classical
  let f:Polynomial ℂ:=∑ i∈Finset.range (m+1),C (v i)*X^i
  have hd:f.natDegree≤ m :=by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc:f.coeff m=1:=by
    unfold f
    rw [finsetSum_coeff]
    simp [hv]
  have hm:f.Monic:=monic_of_natDegree_le_of_coeff_eq_one m hd hc
  have he:f.natDegree=m:=natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc];exact one_ne_zero)
  let L:=f.roots.toList
  have hl:L.length=m:=by simp [L,IsAlgClosed.card_roots_eq_natDegree,he]
  have ex:∃ y:Fin m→ℂ,List.ofFn y=L:=by
    rw [← hl]
    exact ⟨L.get,List.ofFn_get L⟩
  obtain ⟨y,hy⟩:=ex
  refine ⟨y,?_⟩
  intro z
  have hx:f.eval z=poly v m z:=by
    unfold f poly
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C,eval_pow,eval_X]
  rw [← hx,(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm,Lagrange.eval_nodal,
    ← Multiset.coe_toList f.roots,Multiset.map_coe,Multiset.prod_coe]
  change _=(L.map (fun t=>z-t)).prod
  rw [← hy,List.map_ofFn,List.prod_ofFn]
  rfl

theorem avoid_zero (p:Polynomial ℂ) (h:p.eval 1≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ),p.eval t≠0 := by
  classical
  have hp:p≠0:=fun he => h (by rw [he,eval_zero])
  let B:Set ℂ:=↑p.roots.toFinset \ {(0:ℂ)}
  have hf:B.Finite:=p.roots.toFinset.finite_toSet.sdiff
  have hg:Bᶜ ∈ 𝓝 (0:ℂ):=hf.isClosed.isOpen_compl.mem_nhds (by simp [B])
  have hn:∀ᶠ t in 𝓝[≠] (0:ℂ),t≠0:=self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds hg,hn] with t ht ht' he
  exact ht ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he),ht'⟩

theorem move_values (x y:ℂ) (f:Polynomial ℂ) (h:f.eval y≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), f.eval (line x y t)≠0 := by
  have h1:(f.comp (linPoly x y)).eval 1≠0:=by simpa [eval_comp,lin_eval,line] using h
  simpa only [eval_comp,lin_eval] using avoid_zero _ h1
theorem move_ne (x y a b:ℂ) (h:y≠b) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ),line x y t≠line a b t := by
  have h1:(linPoly x y-linPoly a b).eval 1≠0:=by simpa [lin_eval,line,sub_ne_zero] using h
  simpa only [eval_sub,lin_eval,sub_ne_zero] using avoid_zero _ h1
#print axioms polynomial_roots
#print axioms move_values
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix FourierMatching
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

def RootRank (d a g b e:ℕ) : Prop :=
  ∃ (z:Fin a→ℂ) (y:Fin b→Fin (3*d+4)→ℂ)
    (M:Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ),
    (∀ i j,(Lagrange.nodal Finset.univ (y j)).eval (z i)≠0) ∧
    (phi M R (fun i j => (Lagrange.nodal Finset.univ (y j)).eval (z i))).rank=
      min (a*e) (g*b)

theorem root_rank (d a g b e:ℕ) (hg:g≤a)
    (h:e<b→ repaired a b g e (3*d+4)) : RootRank d a g b e := by
  rcases lt_or_ge e b with he|he
  · obtain ⟨z,v,M,R,_,_,hv,hw,_,_,hr⟩:=h he
    choose y hy using fun j => polynomial_roots (3*d+4) (v j) (hv j)
    refine ⟨z,y,M,R,?_,?_⟩
    · intro i j
      rw [hy]
      exact hw i j
    · simp_rw [hy]
      exact hr
  let M:Matrix (Fin g) (Fin a) ℂ := fun i j => if i.castLE hg=j then 1 else 0
  let R:Matrix (Fin b) (Fin e) ℂ := fun i j => if i.castLE he=j then 1 else 0
  let W:Fin a→Fin b→ℂ:=fun _ _ => 1
  let A:=phi M R W
  let f:Fin g × Fin b→Fin a × Fin e:=fun i => (i.1.castLE hg,i.2.castLE he)
  have hminor:A.submatrix id f=1:=by
    ext i j
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    by_cases hi:i=j <;> by_cases hk:k=l <;>
      simp [A,phi,M,R,W,f,Matrix.one_apply,hi,hk]
  have hr:=rank_submatrix_le A id f
  rw [hminor,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr
  refine ⟨fun _ => 1,fun _ _ => 0,M,R,?_,?_⟩
  · simp [Lagrange.eval_nodal]
  · have hl:=rank_le_card_height A
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hl
    rw [min_eq_right (Nat.mul_le_mul hg he)]
    simp only [Lagrange.eval_nodal,sub_zero,Finset.prod_const_one]
    exact le_antisymm hl hr
#print axioms root_rank
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
  FourierMatching Filter PoleFinitePerturbation
open scoped Topology
noncomputable section
set_option maxHeartbeats 5100000
set_option maxRecDepth 7000

theorem line_inj {I:Type} [Fintype I] (x y:I→ℂ) (hi:Function.Injective y) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ),Function.Injective (fun i => line (x i) (y i) t) := by
  change ∀ᶠ t in 𝓝[≠] (0:ℂ),∀ i j,line (x i) (y i) t=line (x j) (y j) t → i=j
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h:i=j
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [move_ne (x i) (y i) (x j) (y j) (hi.ne h)] with t ht he
  exact (ht he).elim

theorem line_nz {I:Type} [Fintype I] (x y:I→ℂ) (hn:∀ i,y i≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ),∀ i,line (x i) (y i) t≠0 := by
  apply eventually_all.mpr
  intro i
  simpa [line] using move_ne (x i) (y i) 0 0 (hn i)

theorem disjoint_values {I:Type} [Fintype I] (S:Set ℂ) (hs:S.Finite) :
    ∃ x:I→ℂ,Function.Injective x ∧ ∀ i,x i∉S := by
  let u:=hs.infinite_compl.natEmbedding Sᶜ
  exact ⟨fun i => (u (Fintype.equivFin I i).val).val,
    fun _ _ he => (Fintype.equivFin I).injective
      (Fin.ext (u.injective (Subtype.ext he))),fun i => (u (Fintype.equivFin I i).val).property⟩

variable {d a g b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

theorem endpoint (x:Nodes T→ℂ) (hi:Function.Injective x) (hn:∀ n,x n≠0) (a:ℕ) :
    ∃ y:Fin a→ℂ,Function.Injective y ∧ (∀ i,y i≠0) ∧ (∀ i n,x n≠y i) ∧
      ∀ i l,(lowPoly x l).eval (y i)≠0 := by
  let bad:Set ℂ:=⋃ l:Fin e,((lowPoly x l).roots.toFinset : Set ℂ)
  have hb:bad.Finite:=Set.finite_iUnion fun l => (lowPoly x l).roots.toFinset.finite_toSet
  obtain ⟨y,hy,ha⟩:=disjoint_values (I:=Fin a) ({0} ∪ Set.range x ∪ bad)
    (((Set.finite_singleton 0).union (Set.finite_range x)).union hb)
  refine ⟨y,hy,fun i h => ha i (.inl (.inl h)),fun i n h => ha i (.inl (.inr ⟨n,h⟩)),?_⟩
  intro i l h
  exact ha i (.inr (Set.mem_iUnion.mpr ⟨l,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (low_nonzero x hi hn l)).mpr h)⟩))

def startNodes (x:Nodes T→ℂ) (y:Fin b→Fin (3*d+4)→ℂ) (n:Nodes T) : ℂ :=
  match n with
  | ⟨.inl j,k⟩ => y j ⟨k.val,by have hk:k.val<3*(d+1)+1+0:=k.isLt;omega⟩
  | ⟨.inr l,k⟩ => x ⟨.inr l,k⟩

def path (x:Nodes T→ℂ) (y:Fin b→Fin (3*d+4)→ℂ) (t:ℂ) (n:Nodes T) :=
  line (startNodes x y n) (x n) t

theorem path_low (x:Nodes T→ℂ) (y:Fin b→Fin (3*d+4)→ℂ) (t:ℂ) (l:Fin e) :
    lowPoly (path x y t) l=lowPoly x l := by
  have he (i:DiagonalDetector.Node d):
      path x y t ⟨.inr l,i⟩=x ⟨.inr l,i⟩:=by simp [path,startNodes,line]
  have hg:LagrangeRightChart.groupNodes T (path x y t) (.inr l)=
      LagrangeRightChart.groupNodes T x (.inr l):=funext he
  unfold lowPoly
  apply Finset.sum_congr rfl
  intro k _
  simp only [LagrangeRightChart.inverseChart,lowSite,hg]
  simp only [path,startNodes,line,sub_self,zero_mul,add_zero]
  rfl

theorem path_high (x:Nodes T→ℂ) (y:Fin b→Fin (3*d+4)→ℂ) (j:Fin b) :
    highPoly (path x y 0) j=Lagrange.nodal Finset.univ (y j) := by
  have he:(fun i => path x y 0 (highSite d j i))=y j:=by
    funext i
    simp [path,startNodes,line,highSite]
  unfold highPoly
  rw [he]
#print axioms endpoint
#print axioms path_low
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
  FourierMatching Filter PoleFinitePerturbation
open scoped Topology
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200
variable {d a g b e:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

theorem root_motion (x:Nodes T→ℂ) (hi:Function.Injective x) (hn:∀ n,x n≠0)
    (z:Fin a→ℂ) (y:Fin b→Fin (3*d+4)→ℂ)
    (M:Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ)
    (hw:∀ i j,(Lagrange.nodal Finset.univ (y j)).eval (z i)≠0)
    (hr:(phi M R (fun i j => (Lagrange.nodal Finset.univ (y j)).eval (z i))).rank=
      min (a*e) (g*b)) : OnRight d a g b e := by
  obtain ⟨u,hu,hu₀,hux,hl⟩:=endpoint x hi hn a
  let X:=path x y
  let L:=fun t i => line (z i) (u i) t
  let W:=fun t i j => (highPoly (X t) j).eval (L t i)
  let A:=fun t => phi M R (W t)
  have h0:W 0=fun i j => (Lagrange.nodal Finset.univ (y j)).eval (z i):=by
    funext i j
    simp [W,X,L,path_high,line]
  have ha:(A 0).rank=min (a*e) (g*b):=by
    unfold A
    rw [h0]
    exact hr
  have hwc (i:Fin a) (j:Fin b):ContinuousAt (fun t => W t i j) 0:=by
    simp only [W,highPoly,Lagrange.eval_nodal]
    apply tendsto_finsetProd
    intro k _
    change ContinuousAt (fun t => L t i-X t (highSite d j k)) 0
    unfold L X path line
    exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have hc:ContinuousAt A 0:=by
    apply continuousAt_pi.mpr
    intro q
    apply continuousAt_pi.mpr
    intro r
    change ContinuousAt (fun t => M q.1 r.1 * R q.2 r.2 / W t r.1 q.2) 0
    exact continuousAt_const.div (hwc _ _) (by rw [h0];exact hw _ _)
  have hX:∀ᶠ t in 𝓝[≠] (0:ℂ), Function.Injective (X t):=line_inj _ _ hi
  have hN:∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ n,X t n≠0:=line_nz _ _ hn
  have hL:∀ᶠ t in 𝓝[≠] (0:ℂ), Function.Injective (L t):=line_inj _ _ hu
  have hZ:∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i,L t i≠0:=line_nz _ _ hu₀
  have hD:∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i n,X t n≠L t i:=by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro n
    exact move_ne _ _ _ _ (hux i n)
  have hP:∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i l,(lowPoly (X t) l).eval (L t i)≠0:=by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro l
    simp only [X,path_low]
    exact move_values _ _ _ (hl i l)
  have hR:∀ᶠ t in 𝓝[≠] (0:ℂ),(A 0).rank≤(A t).rank:=
    (rank_persists A hc).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hx,hn',hil,hz,hd,hp,hr'⟩:=
    (hX.and (hN.and (hL.and (hZ.and (hD.and (hP.and hR)))))).exists
  obtain ⟨p,c,hp',hc',he⟩:=realize_right (X t) hx hn' (L t) hz hd hp R
  refine ⟨L t,M,R,W t,c,p,hil,hz,hp',hc',he,?_⟩
  change (A t).rank=_
  rw [ha] at hr'
  apply le_antisymm _ hr'
  have hv:=rank_le_card_height (A t)
  have hw':=rank_le_card_height (A t).transpose
  rw [rank_transpose] at hw'
  simp only [Fintype.card_prod,Fintype.card_fin] at hv hw'
  exact le_min hw' hv

theorem extra_done : Extra := by
  apply extra_of_right
  intro d a g b e hg hga _ _ h
  obtain ⟨z,y,M,R,hw,hr⟩:=root_rank d a g b e (by omega) h
  obtain ⟨x,hi,hn⟩:=disjoint_values (I:=Nodes (OrderedPathWitness.balanced d b e)) {0} (Set.finite_singleton _)
  exact root_motion x hi (fun n => hn n) z y M R hw hr

theorem rect_from_shared_only (h:Shared) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 :=
  rect_from_charts extra_done h
#print axioms extra_done
#print axioms rect_from_shared_only
end
end ResearchVerification.Friedland.RectH2.CommonFloor

