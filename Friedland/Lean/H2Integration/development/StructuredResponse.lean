import PoleLimit
import BasisLimit


/-! Realize prescribed values at the poles by a monic polynomial of the
required degree. The roots are allowed to coincide only at the limit. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Polynomial Lagrange
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200

theorem prescribed_nodal {w m:ℕ} (hm:w ≤ m) (z:Fin w→ℂ) (hz:Function.Injective z)
    (v:Fin w→ℂ) : ∃ y:Fin m→ℂ,∀ i,(nodal Finset.univ y).eval (z i)=v i := by
  classical
  let r:=fun i => v i-(z i)^m
  let q:=interpolate Finset.univ z r
  have hq:q.degree < m:=by
    have h:=degree_interpolate_lt (s:=Finset.univ) r hz.injOn
    rw [Finset.card_univ,Fintype.card_fin] at h
    exact h.trans_le (by exact_mod_cast hm)
  let f:ℂ[X]:=X^m+q
  have hf:f.Monic:=monic_X_pow_add hq
  have he:f.natDegree=m:=by
    unfold f
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow];exact hq),natDegree_X_pow]
  let L:=f.roots.toList
  have hl:L.length=m:=by simp [L,IsAlgClosed.card_roots_eq_natDegree,he]
  have ex:∃ y:Fin m→ℂ,List.ofFn y=L:=by
    rw [← hl]
    exact ⟨L.get,List.ofFn_get L⟩
  obtain ⟨y,hy⟩:=ex
  refine ⟨y,?_⟩
  intro i
  have hx:f.eval (z i)=v i:=by
    unfold f q
    rw [eval_add,eval_pow,eval_X,eval_interpolate_at_node r hz.injOn (Finset.mem_univ i)]
    unfold r
    rw [add_comm,sub_add_cancel]
  rw [← hx,(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf,eval_nodal,
    ← Multiset.coe_toList f.roots,Multiset.map_coe,Multiset.prod_coe]
  change _=(L.map (fun t=>z i-t)).prod
  rw [← hy,List.map_ofFn,List.prod_ofFn]
  rfl

#print axioms prescribed_nodal
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Response at the distinguished node in every low group, with the
normalizing factor divided out before the limiting process. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
  DiagonalDetector Filter
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
variable {a g d b e w:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def lowValue (x:Nodes T→ℂ) (l:Fin e) (z:ℂ) :=
  let v:Node d→ℂ:=LagrangeRightChart.groupNodes T x (.inr l)
  ∑ k:Fin (d+1),(-1:ℂ)^k.val*z^(3*k.rev.val)*
    (Lagrange.basis Finset.univ v 0).coeff (3*k.val)

theorem lowValue_eq (x:Nodes T→ℂ) (l:Fin e) (z:ℂ) :
    (lowPoly x l).eval z=x (lowSite d l)*lowValue x l z := by
  rw [low_eval,lowValue]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he:LagrangeRightChart.inverseChart T x (rowIndex T 0 (shortOut d l k))
      (lowSite d l)=x (lowSite d l)*
      (Lagrange.basis Finset.univ (LagrangeRightChart.groupNodes T x (.inr l)) 0).coeff (3*k.val):=
    LagrangeRightChart.selected_lagrange T x (.inr l) 0 k
  rw [he]
  exact mul_left_comm _ _ _

theorem value_cont (X:ℂ→Nodes T→ℂ) (l:Fin e) (z:ℂ)
    (hc:∀ n,ContinuousAt (fun t => X t n) 0)
    (hs:∀ i:Node d,i≠0 → X 0 (lowSite d l)≠X 0 ⟨.inr l,i⟩) :
    ContinuousAt (fun t => lowValue (X t) l z) 0 := by
  let v:ℂ→Node d→ℂ:=fun t => LagrangeRightChart.groupNodes T (X t) (.inr l)
  have hv:=coeff_basis_cont Finset.univ v 0 (fun _ => hc _) hs
  unfold lowValue
  apply tendsto_finsetSum
  intro i _
  exact continuousAt_const.mul (hv (3*i.val))

def seriesMatrix (lam:Fin w→ℂ) (M:Fin w→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (x:Nodes T→ℂ) :
    Matrix (Fin g × Fin b) (Fin a × Fin e) ℂ :=
  fun q u => ∑ i,M i q.1 u.1 * (R q.2 u.2 *
    (lowValue x u.2 (lam i)*lam i/(x (lowSite d u.2)-lam i)) /
    (highPoly x q.2).eval (lam i))

theorem response_eq_matrix (lam:Fin w→ℂ) (M:Fin w→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) (x:Nodes T→ℂ) (p:Param T→ℂ)
    (he:∀ i l j,rightFactor (lam i) (actualPoleMoment T p (lam i)) l j =
      R j l * (lowValue x l (lam i)*lam i/(x (lowSite d l)-lam i)) /
        (highPoly x j).eval (lam i)) (Z:Matrix (Fin a) (Fin e) ℂ) :
    response lam M p Z=seriesMatrix lam M R x *ᵥ (fun u => Z u.1 u.2) := by
  funext q
  change ∑ i,(M i * Z * rightFactor (lam i)
    (actualPoleMoment T p (lam i))) q.1 q.2 = _
  rw [Matrix.mulVec,dotProduct]
  simp only [seriesMatrix,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply,he,Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

#print axioms lowValue_eq
#print axioms value_cont
#print axioms response_eq_matrix
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! Simultaneous motion of all the low and high nodes.  Poles and left
factors stay fixed.  No nonvanishing of the low polynomial is needed. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
  DiagonalDetector Filter PoleFinitePerturbation FourierMatching
open scoped Topology
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 7700
variable {a g d b e w:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

theorem realize_normalized (x:Nodes T→ℂ) (hi:Function.Injective x) (hn:∀ n,x n≠0)
    (lam:Fin w→ℂ) (ha:∀ i n,x n≠lam i) (R:Matrix (Fin b) (Fin e) ℂ) :
    ∃ p:Param T→ℂ,MvPolynomial.eval p (jointRegular T lam)≠0 ∧
      ∀ i l j,rightFactor (lam i) (actualPoleMoment T p (lam i)) l j =
        R j l * (lowValue x l (lam i)*lam i/(x (lowSite d l)-lam i)) /
        (highPoly x j).eval (lam i) := by
  let β:=fun j l => R j l / (highPoly x j).eval (x (lowSite d l))
  let p:=realParams x β
  obtain ⟨hr,hv⟩:=triangular_inverse p hi hn (real_triangle x β)
  have hp (i:Fin w):MvPolynomial.eval p (regularPolePoly T (lam i))≠0:=
    (regularPole_iff T p (lam i)).mpr ⟨hr,ha i⟩
  refine ⟨p,(joint_iff T lam p).mpr ⟨hr,hp⟩,?_⟩
  intro i l j
  have he:multiplier p (lowSite d) (lam i) l =
      (lowPoly x l).eval (lam i)*(x (lowSite d l))⁻¹*lam i/(x (lowSite d l)-lam i):=by
    rw [low_eval,multiplier]
    have hu (k:Fin (d+1)):canonicalInverse T p (rowIndex T 0 (shortOut d l k)) (lowSite d l) =
        LagrangeRightChart.inverseChart T x (rowIndex T 0 (shortOut d l k)) (lowSite d l):=
      hv _ l 0
    simp only [hu]
    rfl
  have hg:weight T p (lowSite d l) (.inl j)*(highPoly x j).eval (x (lowSite d l))=R j l:=by
    rw [show p=realParams x β from rfl,at_low]
    exact div_mul_cancel₀ _ (high_disjoint x hi j l)
  have hv':=right_entries p (lowSite d) (lam i) (hp i) (fun j t => x (highSite d j t))
     (high_injective x hi) (fun _ _ => ha i _) (real_support x β)
     (low_unchanged x β hi hn) l j
  rw [lowValue_eq,mul_comm (x (lowSite d l)) _,mul_assoc _ _ (_⁻¹),
    mul_inv_cancel₀ (hn _),mul_one] at he
  rw [← he]
  exact hv'.trans (congrArg (fun y:ℂ => y * multiplier p (lowSite d) (lam i) l /
    (highPoly x j).eval (lam i)) hg)

theorem realized_rank (x:Nodes T→ℂ) (hi:Function.Injective x) (hn:∀ n,x n≠0)
    (lam:Fin w→ℂ) (ha:∀ i n,x n≠lam i) (M:Fin w→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ) :
    ∃ p:Param T→ℂ,MvPolynomial.eval p (jointRegular T lam)≠0 ∧
      Module.finrank ℂ (LinearMap.range (response lam M p))=(seriesMatrix lam M R x).rank := by
  obtain ⟨p,hp,he⟩:=realize_normalized x hi hn lam ha R
  refine ⟨p,hp,?_⟩
  have eq:LinearMap.range (response lam M p)=LinearMap.range (seriesMatrix lam M R x).mulVecLin:=by
    ext v
    constructor
    · rintro ⟨Z,rfl⟩
      exact ⟨_,(response_eq_matrix lam M R x p he Z).symm⟩
    · rintro ⟨y,rfl⟩
      refine ⟨Matrix.of fun i l => y (i,l),?_⟩
      rw [response_eq_matrix lam M R x p he]
      rfl
  rw [eq]
  rfl

theorem series_motion (x:Nodes T→ℂ) (lam:Fin w→ℂ)
    (M:Fin w→Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ)
    (hs:∀ l,∀ i:Node d,i≠0 → x (lowSite d l)≠x ⟨.inr l,i⟩)
    (hd:∀ l i,x (lowSite d l)≠lam i)
    (hw:∀ j i,(highPoly x j).eval (lam i)≠0) :
    ∃ p:Param T→ℂ,MvPolynomial.eval p (jointRegular T lam)≠0 ∧
      (seriesMatrix lam M R x).rank≤Module.finrank ℂ (LinearMap.range (response lam M p)) := by
  obtain ⟨y,hi,hy⟩:=disjoint_values (I:=Nodes T) ({0} ∪ Set.range lam)
    ((Set.finite_singleton _).union (Set.finite_range _))
  let X:=fun t n => line (x n) (y n) t
  have hx:X 0=x:=by funext n;simp [X,line]
  have hc (n:Nodes T):ContinuousAt (fun t => X t n) 0:=by
    unfold X line
    exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hW (j:Fin b) (i:Fin w):ContinuousAt (fun t => (highPoly (X t) j).eval (lam i)) 0:=by
    simp only [highPoly,Lagrange.eval_nodal]
    apply tendsto_finsetProd
    intro k _
    exact continuousAt_const.sub (hc _)
  let A:=fun t => seriesMatrix lam M R (X t)
  have hA:ContinuousAt A 0:=by
    apply continuousAt_pi.mpr
    intro q
    apply continuousAt_pi.mpr
    intro u
    unfold A seriesMatrix
    apply tendsto_finsetSum
    intro i _
    have hv:=value_cont X u.2 (lam i) hc (by rw [hx];exact hs _)
    have hu: X 0 (lowSite d u.2)-lam i≠0:=sub_ne_zero.mpr (by rw [hx];exact hd _ _)
    exact continuousAt_const.mul ((continuousAt_const.mul
      ((hv.mul continuousAt_const).div ((hc _).sub continuousAt_const) hu)).div
        (hW _ _) (by rw [hx];exact hw _ _))
  have hX:∀ᶠ t in 𝓝[≠] (0:ℂ),Function.Injective (X t):=line_inj _ _ hi
  have hN:∀ᶠ t in 𝓝[≠] (0:ℂ),∀ n,X t n≠0:=line_nz _ _ (fun n he => hy n (.inl he))
  have hD:∀ᶠ t in 𝓝[≠] (0:ℂ),∀ i n,X t n≠lam i:=by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro n
    have hd':y n≠lam i:=fun he => hy n (.inr ⟨i,he.symm⟩)
    simpa [X,line] using move_ne (x n) (y n) (lam i) (lam i) hd'
  have hR:∀ᶠ t in 𝓝[≠] (0:ℂ),(A 0).rank≤(A t).rank:=
    (rank_persists A hA).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hn,ha,hr⟩:=(hX.and (hN.and (hD.and hR))).exists
  obtain ⟨p,hp,he⟩:=realized_rank (X t) ht hn lam ha M R
  refine ⟨p,hp,?_⟩
  rw [he]
  unfold A at hr
  rw [hx] at hr
  exact hr

#print axioms realize_normalized
#print axioms realized_rank
#print axioms series_motion
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! The Fourier length can be chosen so the prescription uses at most one
ordinary marker per assigned low group in the low direction. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix OrderedPathWitness
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 7100
variable {d a g b e:ℕ}

theorem assign_low (ha:0<a) (hg:0<g) :
    ∃ m:ℕ,g≤(m+1)*a ∧ Nonempty ((Fin a × Fin m) ↪ Fin g) := by
  let m:=(g-1)/a
  have he:m*a+(g-1)%a=g-1:=Nat.div_add_mod' _ _
  have hm:=Nat.mod_lt (g-1) ha
  refine ⟨m,by rw [Nat.add_mul,one_mul];omega,?_⟩
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm]
  omega

theorem assign_high (h:3*a<4*g) : Nonempty (Fin a ↪ Fin g × Bool) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
  omega

theorem allocated_limit (ha:0<a) (hb:0<b) (hag:a≤g) (hbe:b≤e) :
    ∃ (m:ℕ) (_:Fin a × Fin m ↪ Fin g)
      (M:Fin (m+1+1)→Matrix (Fin g) (Fin a) ℂ) (R:Matrix (Fin b) (Fin e) ℂ)
      (lam:Fin (m+1+1)→ℂ) (x:Fin e→ℂ),
      Function.Injective lam ∧ Function.Injective (fun i => lam i^3) ∧ (∀ i,lam i≠0) ∧
      (∀ i,x i≠0) ∧ (∀ i j,x i≠lam j) ∧ min (a*e) (g*b) ≤ (limitMatrix M R lam x).rank := by
  obtain ⟨m,hgate,⟨assign⟩⟩:=assign_low ha (ha.trans_le hag)
  obtain ⟨C,R,x,_,hn,hr⟩:=low_series_rank ha hb hag hbe hgate
  obtain ⟨lam,hl,hl',hz,h⟩:=separated_cubes (I:=Fin (m+1+1)) _ (Set.finite_range x)
  have he:∀ i j,x i≠lam j:=fun i j hij => h j ⟨i,hij⟩
  obtain ⟨M,hM⟩:=realize_low_series C R lam x hl he
  exact ⟨m,assign,M,R,lam,x,hl,hl',hz,hn,he,hr.symm.le.trans hM⟩
#print axioms assign_low
#print axioms assign_high
#print axioms allocated_limit
end
end ResearchVerification.Friedland.RectH2.CommonFloor

/-! The two opposite inequalities in the positive quotient region.
Both conclusions concern the original response at one set of regular
nodes. A single low weight matrix is used for every pole. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments OrderedPathWitness ActualSupportRank
  PolynomialRightChart RegularRightChart ActualGenericCompletion
  DiagonalDetector
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 7500
variable {a g d b e w:ℕ}
local notation "T" => OrderedPathWitness.balanced d b e

def limitingNodes (z:Fin e→ℂ) (y:Fin b→Fin (3*d+4)→ℂ) (n:Nodes T) : ℂ :=
  match n with
  | ⟨.inl j,k⟩ => y j ⟨k.val,by have hk:k.val<3*(d+1)+1+0:=k.isLt;omega⟩
  | ⟨.inr l,k⟩ => if k.val=0 then z l else 0

theorem limit_high (z:Fin e→ℂ) (y:Fin b→Fin (3*d+4)→ℂ) (j:Fin b) :
    highPoly (limitingNodes z y) j=Lagrange.nodal Finset.univ (y j) := by
  have he:(fun i => limitingNodes z y (highSite d j i))=y j:=by
    funext i
    simp [limitingNodes,highSite]
  unfold highPoly
  rw [he]

theorem limit_low (z:Fin e→ℂ) (y:Fin b→Fin (3*d+4)→ℂ)
    (l:Fin e) (t:ℂ) :
    lowValue (limitingNodes z y) l t=(-1:ℂ)^d*(z l)⁻¹^(3*d) := by
  let v:Node d→ℂ:=LagrangeRightChart.groupNodes T (limitingNodes z y) (.inr l)
  have hv:∀ i:Node d,i≠0 → v i=0:=by
    intro i hi
    have h:i.val≠0:=fun he => hi (Fin.ext he)
    simp [v,LagrangeRightChart.groupNodes,limitingNodes,h]
  exact basis_low_limit d v hv t

theorem obtain_response (z:Fin e→ℂ) (y:Fin b→Fin (3*d+4)→ℂ)
    (lam:Fin w→ℂ) (M:Fin w→Matrix (Fin g) (Fin a) ℂ)
    (R:Matrix (Fin b) (Fin e) ℂ)
    (hz:∀ l,z l≠0) (hd:∀ l i,z l≠lam i) (hl:∀ i,lam i≠0)
    (W:Fin w→Fin b→ℂ) (hw:∀ i j,W i j≠0)
    (hy:∀ i j,(Lagrange.nodal Finset.univ (y j)).eval (lam i)=W i j) :
    ∃ p:Param T→ℂ,MvPolynomial.eval p (jointRegular T lam)≠0 ∧
      (Matrix.of (fun (u:Fin g × Fin b) (v:Fin a × Fin e) =>
        ∑ i,M i u.1 v.1*(R u.2 v.2/(z v.2-lam i)/W i u.2))).rank ≤
      Module.finrank ℂ (LinearMap.range (response lam
        (fun i => (lam i)⁻¹ • M i) p)) := by
  let x:=limitingNodes z y
  let c:=fun l => (-1:ℂ)^d*(z l)⁻¹^(3*d)
  let N:Matrix (Fin b) (Fin e) ℂ:=fun j l => R j l/c l
  have hc (l:Fin e):c l≠0:=mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (inv_ne_zero (hz _)))
  have hs:∀ l,∀ i:Node d,i≠0 → x (lowSite d l)≠x ⟨.inr l,i⟩:=by
    intro l i hi
    have h:i.val≠0:=fun he => hi (Fin.ext he)
    simp [x,lowSite,limitingNodes,h,hz]
  have hh (j:Fin b) (i:Fin w):(highPoly x j).eval (lam i)=W i j:=by
    rw [show x=limitingNodes z y from rfl,limit_high,hy]
  obtain ⟨p,hp,hr⟩:=series_motion x lam (fun i => (lam i)⁻¹ • M i) N hs
    (fun l i => hd l i) (fun j i => (hh j i).symm ▸ hw i j)
  refine ⟨p,hp,le_trans (le_of_eq (congrArg Matrix.rank ?_)) hr⟩
  ext u v
  rw [Matrix.of_apply]
  unfold seriesMatrix
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.smul_apply,smul_eq_mul,hh]
  have hv:lowValue x v.2 (lam i)=c v.2:=limit_low z y v.2 (lam i)
  have h0:x (lowSite d v.2)=z v.2:=rfl
  rw [hv,h0]
  unfold N
  field_simp [hl i,hc v.2,sub_ne_zero.mpr (hd v.2 i),hw i u.2]

def Alloc (w a g:ℕ) : Prop :=
  (∃ m:ℕ,w=m+1+1 ∧ Nonempty ((Fin a × Fin m) ↪ Fin g)) ∨
  (w=3 ∧ Nonempty (Fin a ↪ Fin g × Bool))

def ResponseRank (d a g b e:ℕ) : Prop :=
  ∃ (w:ℕ) (lam:Fin w→ℂ) (M:Fin w→Matrix (Fin g) (Fin a) ℂ),
    Alloc w a g ∧ Function.Injective lam ∧
    Function.Injective (fun i => lam i^3) ∧ (∀ i,lam i≠0) ∧
    ∃ p:Param (OrderedPathWitness.balanced d b e)→ℂ,
      MvPolynomial.eval p (jointRegular (OrderedPathWitness.balanced d b e) lam)≠0 ∧
      min (a*e) (g*b)≤Module.finrank ℂ (LinearMap.range (response lam M p))

theorem low_response (ha:0<a) (hb:0<b) (hag:a≤g) (hbe:b≤e) :
    ResponseRank d a g b e := by
  obtain ⟨m,E,M,R,lam,z,hi,hc,hl,hz,hsep,hr⟩:=allocated_limit ha hb hag hbe
  let W:=fun i (_:Fin b) => (lam i)^(3*d+4)
  let y:Fin b→Fin (3*d+4)→ℂ:=fun _ _ => 0
  have hy (i:Fin (m+1+1)) (j:Fin b):(Lagrange.nodal Finset.univ (y j)).eval (lam i)=W i j:=by
    simp [Lagrange.eval_nodal,y,W]
  let N:=fun i => (lam i)^(3*d+4) • M i
  obtain ⟨p,hp,ht⟩:=obtain_response z y lam N R hz hsep hl W
    (fun i _ => pow_ne_zero _ (hl i)) hy
  refine ⟨m+1+1,lam,_,.inl ⟨m,rfl,⟨E⟩⟩,hi,hc,hl,p,hp,hr.trans (le_trans (le_of_eq (congrArg Matrix.rank ?_)) ht)⟩
  ext u v
  rw [Matrix.of_apply]
  unfold limitMatrix
  apply Finset.sum_congr rfl
  intro i _
  simp only [N,W,Matrix.smul_apply,smul_eq_mul]
  field_simp [hl i,sub_ne_zero.mpr (hsep v.2 i)]

theorem high_response (hg:0<g) (he:0<e) (hga:g≤a) (heb:e≤b) (h:3*a<4*g) :
    ResponseRank d a g b e := by
  obtain ⟨C,R,x,_,hx,hr⟩:=high_series_rank hg he hga heb h
  obtain ⟨lam,hi,hc,hl,hs⟩:=separated_cubes (I:=Fin (2+1)) {1} (Set.finite_singleton _)
  have hn (i:Fin (2+1)):(1:ℂ)≠lam i:=fun hu => hs i hu.symm
  let W:=fun (i:Fin (2+1)) j => (x j^i.val)⁻¹
  choose y hy using fun j => prescribed_nodal (m:=3*d+4) (by omega) lam hi (fun i => W i j)
  let N:=fun i => (1-lam i) • C i
  obtain ⟨p,hp,ht⟩:=obtain_response (fun _ => 1) y lam N R (fun _ => one_ne_zero)
    (fun _ => hn) hl W (fun i j => inv_ne_zero (pow_ne_zero _ (hx j))) (fun i j => hy j i)
  refine ⟨2+1,lam,_,.inr ⟨rfl,assign_high h⟩,hi,hc,hl,p,hp,hr.symm.le.trans (le_trans (le_of_eq (congrArg Matrix.rank ?_)) ht)⟩
  ext u v
  rw [Matrix.of_apply]
  unfold highSeries
  apply Finset.sum_congr rfl
  intro i _
  simp only [N,W,Matrix.smul_apply,smul_eq_mul,div_inv_eq_mul]
  field_simp [sub_ne_zero.mpr (hn i)]

#print axioms obtain_response
#print axioms low_response
#print axioms high_response
end
end ResearchVerification.Friedland.RectH2.CommonFloor
