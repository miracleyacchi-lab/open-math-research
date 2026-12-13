import ResearchVerification.Friedland.RectH2.RationalPoleProjection
import Mathlib.LinearAlgebra.Lagrange

/-! Pinned f1228468 §2 and canonical unbalanced-chain paper §5.
For floor zero the prescribed columns use 1 and 1/(z_i-lambda).
Clear their denominator and count roots, exactly as in the original
residue argument. This is the scalar interpolation component, not
yet the simultaneous realization in the actual triangular chart. -/
namespace ResearchVerification.Friedland.RectH2.PoleInterpolation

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

#print axioms allocate_slots
#print axioms allocated_interpolation
#print axioms constant_residues_zero
#print axioms interpolation_surjective
end ResearchVerification.Friedland.RectH2.PoleInterpolation
