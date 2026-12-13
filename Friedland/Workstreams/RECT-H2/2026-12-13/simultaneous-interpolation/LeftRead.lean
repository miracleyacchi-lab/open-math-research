import Compression
section
set_option maxHeartbeats 1200000
namespace ResearchVerification.Friedland.RectH2.AllocatedInterpolation

open scoped BigOperators
open Polynomial Module

variable {L P : Type} [Fintype L] [Fintype P]

theorem constant_residues_zero
    (z : L → ℂ) (lam : P → ℂ)
    (hz : Function.Injective z) (hlam : Function.Injective lam)
    (hne : ∀ i j, z i ≠ lam j)
    (hc : Fintype.card L < Fintype.card P)
    (c : ℂ) (a : L → ℂ)
    (h : ∀ j, c + ∑ i : L, a i*(z i-lam j)⁻¹ = 0) :
    c = 0 ∧ ∀ i, a i = 0 := by
  classical
  let N := Lagrange.nodal Finset.univ z
  let E (i : L) := Lagrange.nodal (Finset.univ.erase i) z
  let Q := Polynomial.C c*N-∑ i : L, Polynomial.C (a i)*E i
  have hN : N.natDegree = Fintype.card L := by simp [N]
  have hE (i : L) : (E i).natDegree ≤ Fintype.card L := by
    change (Lagrange.nodal (Finset.univ.erase i) z).natDegree ≤ Fintype.card L
    rw [Lagrange.natDegree_nodal]
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq Finset.card_univ
  have hcd : (Polynomial.C c*N).natDegree ≤ Fintype.card L :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,hN,zero_add])
  have hsd : (∑ i : L, Polynomial.C (a i)*E i).natDegree ≤ Fintype.card L := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact Polynomial.natDegree_mul_le.trans
      (by simpa only [Polynomial.natDegree_C,zero_add] using hE i)
  have hdeg : Q.natDegree ≤ Fintype.card L :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hcd hsd)
  have hscale (j : P) (i : L) :
      (z i-lam j)⁻¹*N.eval (lam j) = -(E i).eval (lam j) := by
    have heq := congrArg (Polynomial.eval (lam j))
      (Lagrange.nodal_eq_mul_nodal_erase (v:=z) (Finset.mem_univ i))
    have H : N.eval (lam j) = (lam j-z i)*(E i).eval (lam j) := by
      simpa only [N,E,Polynomial.eval_mul,Polynomial.eval_sub,
        Polynomial.eval_X,Polynomial.eval_C] using heq
    rw [H,← mul_assoc]
    have hh : (z i-lam j)⁻¹*(lam j-z i) = -1 := by
      field_simp [sub_ne_zero.mpr (hne i j)]
      ring
    rw [hh,neg_one_mul]
  have hval (j : P) : Q.eval (lam j) = 0 := by
    calc
      _ = c*N.eval (lam j)-∑ i : L, a i*(E i).eval (lam j) := by
        simp only [Q,Polynomial.eval_sub,Polynomial.eval_mul,
          Polynomial.eval_C,Polynomial.eval_finsetSum]
      _ = c*N.eval (lam j)+∑ i : L,
          (a i*(z i-lam j)⁻¹)*N.eval (lam j) := by
        rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc,hscale]
        ring
      _ = (c+∑ i : L, a i*(z i-lam j)⁻¹)*N.eval (lam j) := by
        rw [add_mul,Finset.sum_mul]
      _ = 0 := by rw [h j,zero_mul]
  have hQ : Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hlam hval
      (hdeg.trans_lt hc)
  have ha (i : L) : a i = 0 := by
    have hN0 : N.eval (z i) = 0 :=
      Lagrange.eval_nodal_at_node (v:=z) (Finset.mem_univ i)
    have hEi : (E i).eval (z i) ≠ 0 := by
      apply Lagrange.eval_nodal_not_at_node
      intro j hj hzij
      exact (Finset.mem_erase.mp hj).1 (hz hzij).symm
    have hsum : (∑ j : L, a j*(E j).eval (z i)) =
        a i*(E i).eval (z i) := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        have hzero : (E j).eval (z i) = 0 :=
          Lagrange.eval_nodal_at_node (v:=z)
            (Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ i⟩)
        rw [hzero,mul_zero]
      · simp
    have H := congrArg (Polynomial.eval (z i)) hQ
    have H' : -(a i*(E i).eval (z i)) = 0 := by
      simpa only [Q,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_zero,
        hN0,mul_zero,hsum,zero_sub] using H
    exact (mul_eq_zero.mp (neg_eq_zero.mp H')).resolve_right hEi
  have hp : 0 < Fintype.card P := by omega
  let hP : Nonempty P := Fintype.card_pos_iff.mp hp
  obtain ⟨j⟩ := hP
  have H := h j
  simp only [ha,zero_mul,Finset.sum_const_zero,add_zero] at H
  exact ⟨H,ha⟩

noncomputable def interpolation (z : L → ℂ) (lam : P → ℂ) :
    (Unit ⊕ L → ℂ) →ₗ[ℂ] (P → ℂ) where
  toFun v j := v (.inl ())+∑ i : L, v (.inr i)*(z i-lam j)⁻¹
  map_add' v w := by
    funext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,
      Finset.mul_sum,mul_assoc]

theorem interpolation_surjective
    (z : L → ℂ) (lam : P → ℂ)
    (hz : Function.Injective z) (hlam : Function.Injective lam)
    (hne : ∀ i j, z i ≠ lam j)
    (hc : Fintype.card P = 1+Fintype.card L) :
    Function.Surjective (interpolation z lam) := by
  classical
  let f := interpolation z lam
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    have H := LinearMap.mem_ker.mp hv
    have H' (j : P) : v (.inl ())+
        ∑ i : L, v (.inr i)*(z i-lam j)⁻¹ = 0 := congrFun H j
    obtain ⟨h0,h1⟩ := constant_residues_zero z lam hz hlam hne
      (by omega) (v (.inl ())) (fun i => v (.inr i)) H'
    have hv0 : v = 0 := by
      funext q
      rcases q with ⟨⟩|i
      · exact h0
      · exact h1 i
    rw [hv0]
    exact Submodule.zero_mem _
  change Function.Surjective f
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi]
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
    Fintype.card_unit,hc]

section Allocated
variable {B U : Type} {S T : B → Type} [Fintype U]
  [∀ b,Fintype (S b)] [∀ b,Fintype (T b)]

/-- Finite capacity assigns distinct low slots to all marked
high-group/slot pairs, not independently to each high group. -/
theorem allocate_slots [Fintype B]
    (h : (∑ b : B,Fintype.card (S b))≤Fintype.card U) :
    Nonempty ((Sigma S) ↪ U) := by
  classical
  have hc : Fintype.card (Sigma S)≤Fintype.card U := by
    rw [Fintype.card_sigma]
    exact h
  let e := Fintype.equivFin (Sigma S)
  let f := Fintype.equivFin U
  refine ⟨⟨fun i => f.symm ⟨(e i).val,(e i).isLt.trans_le hc⟩,?_⟩⟩
  intro a b hab
  apply e.injective
  apply Fin.ext
  exact congrArg (fun x : Fin (Fintype.card U) => x.val) (f.symm.injective hab)

/-- Original floor-zero interpolation with shared low slots. Every
group gets its own marked slots, while the coefficients c on the
entire low slot space are chosen only once. This allows different
numbers of prescriptions (two poles, or two poles plus a donor)
for different high groups. -/
theorem allocated_interpolation
    (e : (Sigma S) ↪ U)
    (z : U → ℂ) (hz : Function.Injective z)
    (lam : ∀ b,T b → ℂ) (hl : ∀ b,Function.Injective (lam b))
    (hne : ∀ b i j,z (e ⟨b,i⟩)≠lam b j)
    (hc : ∀ b,Fintype.card (T b)=1+Fintype.card (S b))
    (q : B → U → ℂ)
    (hq : ∀ b i,q b (e ⟨b,i⟩)=1)
    (hzero : ∀ b u,(∀ i : S b,e ⟨b,i⟩≠u) → q b u=0)
    (target : ∀ b,T b → ℂ) :
    ∃ a : B → ℂ,∃ c : U → ℂ,
      ∀ b j,a b+∑ u : U,c u*q b u*(z u-lam b j)⁻¹=target b j := by
  classical
  have hloc (b : B) : ∃ v : Unit ⊕ S b → ℂ,
      interpolation (fun i : S b => z (e ⟨b,i⟩)) (lam b) v=target b := by
    apply interpolation_surjective _ _ _ (hl b) (hne b) (hc b)
    intro i j he
    have h : (⟨b,i⟩ : Sigma S)=⟨b,j⟩ := e.injective (hz he)
    cases h
    rfl
  choose v hv using hloc
  let a : B → ℂ := fun b => v b (.inl ())
  let c : U → ℂ := fun u =>
    if h : ∃ i : Sigma S,e i=u then
      v (Classical.choose h).1 (.inr (Classical.choose h).2)
    else 0
  have hcoeff (b : B) (i : S b) : c (e ⟨b,i⟩)=v b (.inr i) := by
    have h : ∃ k : Sigma S,e k=e ⟨b,i⟩ := ⟨⟨b,i⟩,rfl⟩
    dsimp only [c]
    rw [dif_pos h]
    have he : Classical.choose h=⟨b,i⟩ := e.injective (Classical.choose_spec h)
    rw [he]
  refine ⟨a,c,?_⟩
  intro b j
  let f : S b → U := fun i => e ⟨b,i⟩
  have hf : Function.Injective f := by
    intro i k h
    have he : (⟨b,i⟩ : Sigma S)=⟨b,k⟩ := e.injective h
    cases he
    rfl
  have hsum :
      (∑ u : U,c u*q b u*(z u-lam b j)⁻¹)=
        ∑ i : S b,v b (.inr i)*(z (e ⟨b,i⟩)-lam b j)⁻¹ := by
    calc
      _ = ∑ u ∈ Finset.univ.image f,c u*q b u*(z u-lam b j)⁻¹ := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hu
        have hnone (i : S b) : e ⟨b,i⟩≠u := by
          intro he
          exact hu (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he⟩)
        rw [hzero b u hnone,mul_zero,zero_mul]
      _ = ∑ i : S b,v b (.inr i)*(z (e ⟨b,i⟩)-lam b j)⁻¹ := by
        rw [Finset.sum_image hf.injOn]
        apply Finset.sum_congr rfl
        intro i _
        change c (e ⟨b,i⟩)*q b (e ⟨b,i⟩)*(z (e ⟨b,i⟩)-lam b j)⁻¹=_
        rw [hcoeff,hq,mul_one]
  rw [hsum]
  exact congrFun (hv b) j

end Allocated
end ResearchVerification.Friedland.RectH2.AllocatedInterpolation

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments TriangularPoleInterpolation Polynomial
open scoped BigOperators
variable {B L:Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
theorem chart_injective (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (hx : ∀ b,Function.Injective (x b)) (hz : ∀ l,Function.Injective (z l))
    (hx0 : ∀ b i,x b i ≠ 0) (hz0 : ∀ l i,z l i ≠ 0) :
    Function.Injective (chart x z beta).mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  have hH (b : B) : (fun j : Fin 5 => v (highNode b j))=0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hx b)
    intro i
    have H := congrFun hv (highNode b i)
    rw [high_action] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hx0 b i))
  have hhigh (b : B) (j : Fin 5) : v (highNode b j)=0 := congrFun (hH b) j
  have hL (l : L) : (fun j : Fin 2 => v (lowNode l j))=0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hz l)
    intro i
    have H := congrFun hv (lowNode l i)
    rw [low_action] at H
    simp only [highValue,hhigh,mul_zero,Finset.sum_const_zero,zero_add] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hz0 l i))
  funext n
  rcases n with ⟨b,i⟩
  rcases b with b|l
  · exact hhigh b i
  · exact congrFun (hL l) i

theorem exists_inverse (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (hx : ∀ b,Function.Injective (x b)) (hz : ∀ l,Function.Injective (z l))
    (hx0 : ∀ b i,x b i ≠ 0) (hz0 : ∀ l i,z l i ≠ 0) :
    ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,V*chart x z beta=1 := by
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (FiniteDeformation.transpose_surjective _ (chart_injective x z beta hx hz hx0 hz0))
  refine ⟨C.transpose,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
    using congrArg (fun M : Matrix (Nodes B L) (Nodes B L) ℂ => M.transpose) hC

theorem inverse_pole (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i ≠ 0)
    (hz0 : ∀ l i,z l i ≠ 0) (lam : ℂ)
    (hxl : ∀ b i,x b i ≠ lam) (hzl : ∀ l i,z l i ≠ lam)
    (b : B) :
    let f := Lagrange.nodal Finset.univ (x b)
    let v := V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))
    v (highNode b 4)= -(lam/f.eval lam) ∧
      (∀ l i,lowValue v l (z l i)=
        beta b l i*(lam*f.eval (z l i)/((z l i-lam)*f.eval lam))) := by
  classical
  dsimp only
  let P := poleInterpolant (x b) lam
  let rhs : Nodes B L → ℂ := fun n => (nodes x z n-lam)⁻¹*
    chart x z beta n (highNode b 1)
  have hR (c : B) (i : Fin 5) : rhs (highNode c i)=
      (x c i)⁻¹*(if c=b then P.eval (x c i) else 0) := by
    by_cases hc : c=b
    · subst c
      rw [if_pos rfl,pole_at_node (x b) (hx b) lam i]
      change (x b i-lam)⁻¹*((if b=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^1)=
        (x b i)⁻¹*(x b i/(x b i-lam))
      simp only [ite_true,pow_one,one_mul,div_eq_mul_inv]
      ring
    · rw [if_neg hc,mul_zero]
      change (x c i-lam)⁻¹*
        ((if b=c then (1:ℂ) else 0)*(x c i)⁻¹*(x c i)^1)=0
      simp [Ne.symm hc]
  obtain ⟨hH,hL⟩ := inverse_coordinates x z beta V hV hx hx0 hz0 b P
    (pole_degree (x b) (hx b) lam) rhs hR
  change (V.mulVec rhs) (highNode b 4)=_ ∧ _
  refine ⟨?_,?_⟩
  · have H := hH b 4
    simp only [ite_true] at H
    exact H.trans (pole_top_five (x b) (hx b) lam (hxl b))
  · intro l i
    change lowValue (V.mulVec rhs) l (z l i)=_
    rw [hL]
    have hrow : rhs (lowNode l i)=beta b l i*(z l i-lam)⁻¹ := by
      change (z l i-lam)⁻¹*(beta b l i*(z l i)⁻¹*(z l i)^1)=_
      rw [pow_one,mul_assoc (beta b l i),inv_mul_cancel₀ (hz0 l i),mul_one]
      ring
    rw [hrow]
    calc
      _ = beta b l i*(z l i/(z l i-lam)-P.eval (z l i)) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [show z l i/(z l i-lam)-P.eval (z l i)=_ from
          pole_residual (by decide : 0 < 5) (x b) (hx b) lam
            (z l i) (hxl b) (hzl l i)]

theorem normalized_pole_data
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V*chart x z beta=1)
    (hx : ∀ b,Function.Injective (x b)) (hx0 : ∀ b i,x b i≠0)
    (hz0 : ∀ l i,z l i≠0) (lam : ℂ) (hlam : lam≠0)
    (hxl : ∀ b i,x b i≠lam) (hzl : ∀ l i,z l i≠lam) (b : B) :
    let f := Lagrange.nodal Finset.univ (x b)
    let a := -(lam/f.eval lam)
    let v := V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))
    a≠0 ∧ (∀ c,v (highNode c 4)=if c=b then a else 0) ∧
      (∀ l i,lowValue v l (z l i)=
        a*(-(beta b l i*f.eval (z l i)))*(z l i-lam)⁻¹) := by
  classical
  dsimp only
  let f := Lagrange.nodal Finset.univ (x b)
  let a := -(lam/f.eval lam)
  have hf : f.eval lam≠0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hxl b i)
  refine ⟨neg_ne_zero.mpr (div_ne_zero hlam hf),?_,?_⟩
  · intro c
    exact inverse_pole_high_final x z beta V hV hx hx0 hz0 lam hxl c b
  · intro l i
    rw [(inverse_pole x z beta V hV hx hx0 hz0 lam hxl hzl b).2 l i]
    change beta b l i*(lam*f.eval (z l i)/((z l i-lam)*f.eval lam))=
      a*(-(beta b l i*f.eval (z l i)))*(z l i-lam)⁻¹
    simp only [a,div_eq_mul_inv,_root_.mul_inv_rev]
    ring

/-- A row of the freely prescribable left map, expressed using the
two evaluations of each low polynomial. This reads actual inverse
coordinates. The residue formula follows for every normalized
pole or donor column with the common high group b. -/
noncomputable def freeCoordinateRead (z : L → Fin 2 → ℂ)
    (a : B → ℂ) (c : L → Fin 2 → ℂ) (v : Nodes B L → ℂ) : ℂ :=
  (∑ b : B,a b*v (highNode b 4))+
    ∑ l : L,∑ i : Fin 2,c l i*lowValue v l (z l i)

omit [DecidableEq L] in
theorem freeCoordinateRead_normalized
    (z : L → Fin 2 → ℂ) (a : B → ℂ) (c : L → Fin 2 → ℂ)
    (v : Nodes B L → ℂ) (b : B) (scale lam : ℂ)
    (q : L → Fin 2 → ℂ)
    (hH : ∀ k,v (highNode k 4)=if k=b then scale else 0)
    (hL : ∀ l i,lowValue v l (z l i)=scale*q l i*(z l i-lam)⁻¹) :
    freeCoordinateRead z a c v =
      scale*(a b+∑ l : L,∑ i : Fin 2,c l i*q l i*(z l i-lam)⁻¹) := by
  classical
  unfold freeCoordinateRead
  simp only [hH,hL,mul_ite,mul_zero]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      ring
  · intro k _ hk
    simp [hk]
  · simp

section JointNormalized
variable {S T : B → Type}
  [∀ b,Fintype (S b)] [∀ b,Fintype (T b)]

omit [DecidableEq B] [DecidableEq L] [Fintype B] [Fintype L] in
/-- The original assignment of one or two marked nodes per high
group. Each normalized residue is one on its allocated slot and
zero off that group's slots. All beta entries are chosen on the
same triangular evaluation chart. -/
theorem exists_allocated_beta
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (e : (Sigma S) ↪ (L × Fin 2))
    (hxz : ∀ b k l i,x b k≠z l i) :
    ∃ beta : B → L → Fin 2 → ℂ,
      (∀ b (i : S b),
        let u := e ⟨b,i⟩;
        -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval
          (z u.1 u.2))=1) ∧
      (∀ b l i,(∀ k : S b,e ⟨b,k⟩≠(l,i)) →
        -(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i))=0) := by
  classical
  let f (b : B) := Lagrange.nodal Finset.univ (x b)
  have hf (b : B) (l : L) (i : Fin 2) : (f b).eval (z l i)≠0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro k _
    exact Ne.symm (hxz b k l i)
  let beta (b : B) (l : L) (i : Fin 2) : ℂ :=
    if ∃ k : S b,e ⟨b,k⟩=(l,i) then -((f b).eval (z l i))⁻¹ else 0
  refine ⟨beta,?_,?_⟩
  · intro b i
    let u := e ⟨b,i⟩;
    change -(beta b u.1 u.2*(f b).eval (z u.1 u.2))=1
    have he : ∃ k : S b,e ⟨b,k⟩=(u.1,u.2) := ⟨i,rfl⟩
    rw [show beta b u.1 u.2=-((f b).eval (z u.1 u.2))⁻¹ from if_pos he,
      neg_mul,neg_neg,inv_mul_cancel₀ (hf b u.1 u.2)]
  · intro b l i h
    have he : ¬ ∃ k : S b,e ⟨b,k⟩=(l,i) := fun ⟨k,hk⟩ => h k hk
    rw [show beta b l i=0 from if_neg he,zero_mul,neg_zero]

omit [DecidableEq L] in
/-- Prescribe all normalized actual inverse columns simultaneously,
with one common free-coordinate row. The family of columns may
contain the two pole vectors or the actual donor vectors; their
normalization identities were proved in the preceding lemmas. -/
theorem joint_normalized_read
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (e : (Sigma S) ↪ (L × Fin 2))
    (hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2))
    (lam : ∀ b,T b → ℂ) (hl : ∀ b,Function.Injective (lam b))
    (hne : ∀ b i j,z (e ⟨b,i⟩).1 (e ⟨b,i⟩).2≠lam b j)
    (hc : ∀ b,Fintype.card (T b)=1+Fintype.card (S b))
    (hq : ∀ b (i : S b),
      let u := e ⟨b,i⟩;
      -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval
        (z u.1 u.2))=1)
    (hzq : ∀ b l i,(∀ k : S b,e ⟨b,k⟩≠(l,i)) →
      -(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i))=0)
    (v : ∀ b,T b → Nodes B L → ℂ)
    (scale : ∀ b,T b → ℂ) (hscale : ∀ b j,scale b j≠0)
    (hH : ∀ b j k,v b j (highNode k 4)=if k=b then scale b j else 0)
    (hL : ∀ b j l i,lowValue (v b j) l (z l i)=
      scale b j*(-(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval
        (z l i)))*(z l i-lam b j)⁻¹)
    (target : ∀ b,T b → ℂ) :
    ∃ a : B → ℂ,∃ c : L → Fin 2 → ℂ,
      ∀ b j,freeCoordinateRead z a c (v b j)=target b j := by
  classical
  let q (b : B) (u : L × Fin 2) :=
    -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval (z u.1 u.2))
  obtain ⟨a,c,h⟩ := AllocatedInterpolation.allocated_interpolation e
    (fun u : L × Fin 2 => z u.1 u.2) hz lam hl hne hc q hq
    (fun b u hu => hzq b u.1 u.2 hu)
    (fun b j => target b j/scale b j)
  refine ⟨a,fun l i => c (l,i),?_⟩
  intro b j
  rw [freeCoordinateRead_normalized z a (fun l i => c (l,i))
    (v b j) b (scale b j) (lam b j)
    (fun l i => q b (l,i)) (hH b j) (hL b j)]
  have he := h b j
  rw [Fintype.sum_prod_type] at he
  rw [he,mul_div_cancel₀ _ (hscale b j)]

/-- Convert low evaluations back to the actual coefficient columns
of the free row. No additional independent inverse entries appear. -/
noncomputable def freeRow (z : L → Fin 2 → ℂ)
    (a : B → ℂ) (c : L → Fin 2 → ℂ) : Nodes B L → ℂ
  | ⟨.inl b,j⟩ => if j.val=4 then a b else 0
  | ⟨.inr l,j⟩ => ∑ i : Fin 2,c l i*(z l i)^j.val

omit [DecidableEq B] [DecidableEq L] in
theorem freeRow_reads (z : L → Fin 2 → ℂ)
    (a : B → ℂ) (c : L → Fin 2 → ℂ) (v : Nodes B L → ℂ) :
    (∑ n : Nodes B L,freeRow z a c n*v n)=freeCoordinateRead z a c v := by
  classical
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change ((∑ b : B,∑ j : Fin 5,(if j.val=4 then a b else 0)*v (highNode b j))+
    (∑ l : L,∑ j : Fin 2,(∑ i : Fin 2,c l i*(z l i)^j.val)*v (lowNode l j)))=_
  unfold freeCoordinateRead
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (4:Fin 5)]
    · rfl
    · intro i _ hi
      have hval : i.val≠4 := fun he => hi (Fin.ext he)
      simp [hval]
    · simp
  · apply Finset.sum_congr rfl
    intro l _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold lowValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [DecidableEq B] [DecidableEq L] [∀ b,Fintype (T b)] in
/-- Assemble all selected free rows into the original projection
matrix. The high rows and the prescribed high coefficient columns
are unchanged; both low coefficient columns remain free. -/
theorem projection_of_readers
    (z : L → Fin 2 → ℂ)
    (v : ∀ b,T b → Nodes B L → ℂ)
    (target : L → ∀ b,T b → ℂ)
    (E : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ)
    (hread : ∀ l : L,∃ a : B → ℂ,∃ c : L → Fin 2 → ℂ,
      ∀ b j,freeCoordinateRead z a c (v b j)=
        target l b j-(E.mulVec (v b j)) ⟨.inr l,0⟩) :
    ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
      (∀ o b (k : Fin 5),k.val≠4 → F o (highNode b k)=E o (highNode b k)) ∧
      (∀ b (k : Fin 2) n,F ⟨.inl b,k⟩ n=E ⟨.inl b,k⟩ n) ∧
      (∀ l b j,(F.mulVec (v b j)) ⟨.inr l,0⟩=target l b j) := by
  classical
  choose a c hr using hread
  let C : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ :=
    fun o n => match o.1 with
      | .inl _ => 0
      | .inr l => freeRow z (a l) (c l) n
  let F := E+C
  refine ⟨F,?_,?_,?_⟩
  · rintro ⟨g,i⟩ b k hk
    rcases g with g|g
    · change E _ _ + (0:ℂ) = _
      exact add_zero _
    · change E _ _ + (if k.val = 4 then a g b else 0) = _
      rw [if_neg hk,add_zero]
  · intro b k n
    change E _ _ + (0:ℂ) = _
    exact add_zero _
  · intro l b j
    change ((E+C).mulVec (v b j)) ⟨.inr l,0⟩=_
    rw [Matrix.add_mulVec]
    change (E.mulVec (v b j)) ⟨.inr l,0⟩+
      (∑ n : Nodes B L,freeRow z (a l) (c l) n*v b j n)=_
    rw [freeRow_reads,hr l b j]
    ring

/-- The original four moment conditions and arbitrary prescribed
values hold simultaneously on one actual free projection.
This removes the affine offset of the fixed row selector; the
joint rank-open condition is a separate next step. -/
theorem joint_prescribed_projection
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (beta : B → L → Fin 2 → ℂ)
    (e : (Sigma S) ↪ (L × Fin 2))
    (hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2))
    (lam : ∀ b,T b → ℂ) (hl : ∀ b,Function.Injective (lam b))
    (hne : ∀ b i j,z (e ⟨b,i⟩).1 (e ⟨b,i⟩).2≠lam b j)
    (hc : ∀ b,Fintype.card (T b)=1+Fintype.card (S b))
    (hq : ∀ b (i : S b),
      let u := e ⟨b,i⟩;
      -(beta b u.1 u.2*(Lagrange.nodal Finset.univ (x b)).eval
        (z u.1 u.2))=1)
    (hzq : ∀ b l i,(∀ k : S b,e ⟨b,k⟩≠(l,i)) →
      -(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval (z l i))=0)
    (v : ∀ b,T b → Nodes B L → ℂ)
    (scale : ∀ b,T b → ℂ) (hscale : ∀ b j,scale b j≠0)
    (hH : ∀ b j k,v b j (highNode k 4)=if k=b then scale b j else 0)
    (hL : ∀ b j l i,lowValue (v b j) l (z l i)=
      scale b j*(-(beta b l i*(Lagrange.nodal Finset.univ (x b)).eval
        (z l i)))*(z l i-lam b j)⁻¹)
    (target : L → ∀ b,T b → ℂ) :
    ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
      (∀ o i,F o (colIndex lengths 1 i)=0) ∧
      (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
      (∀ o i,F o (rowIndex lengths 1 (low lengths i))=
        (if o=low lengths i then 1 else 0)) ∧
      (∀ o i,F o (rowIndex lengths 1 (high lengths i))=
        (if o=high lengths i then 1 else 0)) ∧
      (∀ l b j,(F.mulVec (v b j)) ⟨.inr l,0⟩=target l b j) := by
  classical
  let E : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ :=
    fun o n => if rowIndex lengths 1 o=n then 1 else 0
  have hread (l : L) : ∃ a : B → ℂ,∃ c : L → Fin 2 → ℂ,
      ∀ b j,freeCoordinateRead z a c (v b j)=
        target l b j-(E.mulVec (v b j)) ⟨.inr l,0⟩ :=
    joint_normalized_read x z beta e hz lam hl hne hc hq hzq
      v scale hscale hH hL (fun b j => target l b j-(E.mulVec (v b j)) ⟨.inr l,0⟩)
  obtain ⟨F,hfix,_,hvals⟩ := projection_of_readers z v target E hread
  have hrow (o : Output (lengths (B:=B) (L:=L))) (b : B) (k : Fin 2) :
      F o (rowIndex lengths 1 ⟨.inl b,k⟩)=
        (if o=⟨.inl b,k⟩ then 1 else 0) := by
    let j : Fin 5 := ⟨3*k.val,by have hk := k.isLt; omega⟩
    have hn : rowIndex lengths 1 ⟨.inl b,k⟩=highNode (L:=L) b j := rfl
    have hj : j.val≠4 := by
      change 3*k.val≠4
      omega
    rw [hn,hfix o b j hj,← hn]
    change (if rowIndex lengths 1 o=rowIndex lengths 1 ⟨.inl b,k⟩ then 1 else 0)=_
    simp only [(row_injective lengths 1).eq_iff]
  refine ⟨F,?_,?_,?_,?_,hvals⟩
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · let k : Fin 5 := ⟨3*i.val+1,by have hi : i.val<1 := i.isLt; omega⟩
      have hk : k.val≠4 := by
        change 3*i.val+1≠4
        have hi : i.val<1 := i.isLt
        omega
      have he : colIndex lengths 1 ⟨.inl b,i⟩=highNode (L:=L) b k := rfl
      rw [he,hfix o b k hk,← he]
      exact if_neg (row_ne_col lengths 1 o ⟨.inl b,i⟩)
    · exact Fin.elim0 i
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · let k : Fin 5 := ⟨3*i.val+2,by have hi : i.val<1 := i.isLt; omega⟩
      have hk : k.val≠4 := by
        change 3*i.val+2≠4
        omega
      have he : oneIndex lengths 1 ⟨.inl b,i⟩=highNode (L:=L) b k := rfl
      rw [he,hfix o b k hk,← he]
      exact if_neg (row_ne_one lengths 1 o ⟨.inl b,i⟩)
    · exact Fin.elim0 i
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · exact hrow o b ⟨i.val,by have hi : i.val<1 := i.isLt; omega⟩
    · exact Fin.elim0 i
  · rintro o ⟨b,i⟩
    rcases b with b|l
    · exact hrow o b ⟨i.val+1,by have hi : i.val<1 := i.isLt; omega⟩
    · exact Fin.elim0 i

end JointNormalized

set_option maxHeartbeats 1200000 in
theorem simultaneous_read {n : ℕ} (hn : 1 ≤ n)
    (slots : Fintype.card B * (n-1) ≤ Fintype.card L * 2)
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (hx : ∀ b, Function.Injective (x b))
    (hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2))
    (hx0 : ∀ b i,x b i≠0) (hz0 : ∀ l i,z l i≠0) (hxz : ∀ b k l i,x b k≠z l i)
    (lam : Fin n → ℂ) (hi : Function.Injective lam) (hl : ∀ i,lam i≠0)
    (hxl : ∀ b k i,x b k≠lam i) (hzl : ∀ l j i,z l j≠lam i) :
    ∃ beta : B → L → Fin 2 → ℂ, ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,
      V*chart x z beta=1 ∧
      ∀ target : L → B → Fin n → ℂ,
        ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
          (∀ o i,F o (colIndex lengths 1 i)=0) ∧
          (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
          (∀ o i,F o (rowIndex lengths 1 (low lengths i))=
            (if o=low lengths i then 1 else 0)) ∧
          (∀ o i,F o (rowIndex lengths 1 (high lengths i))=
            (if o=high lengths i then 1 else 0)) ∧
          (∀ l b j, (F * V * diagonal (fun t => (nodes x z t-lam j)⁻¹) *
            columns lengths 1 (nodes x z) (weights beta)) ⟨.inr l,0⟩
              ⟨.inl b,(0:Fin 1)⟩=target l b j) := by
  classical
  let S := fun _ : B => Fin (n-1)
  let T := fun _ : B => Fin n
  obtain ⟨e⟩ : Nonempty ((Sigma S) ↪ L × Fin 2) := by
    apply AllocatedInterpolation.allocate_slots
    simpa [S,Fintype.card_prod] using slots
  obtain ⟨beta,hq,hzq⟩ := exists_allocated_beta x z e hxz
  have hj (l : L) : Function.Injective (z l) := by
    intro i j he
    exact congrArg Prod.snd (hz (show z (l,i).1 (l,i).2=z (l,j).1 (l,j).2 from he))
  obtain ⟨V,hV⟩ := exists_inverse x z beta hx hj hx0 hz0
  let v (b : B) (j : Fin n) := V.mulVec (fun t => (nodes x z t-lam j)⁻¹*
      chart x z beta t (highNode b 1))
  let scale (b : B) (j : Fin n) := -(lam j/(Lagrange.nodal Finset.univ (x b)).eval (lam j))
  have hv := fun b j => normalized_pole_data x z beta V hV hx hx0 hz0 (lam j) (hl j)
    (fun c i => hxl c i j) (fun l i => hzl l i j) b
  refine ⟨beta,V,hV,?_⟩
  intro target
  obtain ⟨F,h₁,h₂,h₃,h₄,h₅⟩ := joint_prescribed_projection (T:=T) x z beta e hz
    (fun _ => lam) (fun _ => hi) (fun _ _ _ => hzl _ _ _) (fun b => by simp only [T,S,Fintype.card_fin];omega)
    hq hzq v scale (fun b j => (hv b j).1) (fun b j => (hv b j).2.1)
    (fun b j => (hv b j).2.2) target
  refine ⟨F,h₁,h₂,h₃,h₄,?_⟩
  intro l b j
  specialize h₅ l b j
  unfold v at h₅
  rw [Matrix.mulVec_mulVec] at h₅
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  change (∑ t, (F*V) ⟨.inr l,0⟩ t * (nodes x z t-lam j)⁻¹ *
    chart x z beta t (highNode b 1))=_
  simpa only [Matrix.mulVec,dotProduct,mul_assoc] using h₅

end ResearchVerification.Friedland.RectH2.TriangularLeftChart
end
