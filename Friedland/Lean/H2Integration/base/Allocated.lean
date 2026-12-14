import ActualCauchy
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
end ResearchVerification.Friedland.RectH2.PoleInterpolation
namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix WeightedMoments AlignedSingleProduct
open scoped BigOperators
noncomputable section
variable {a g u d n : ℕ}

def place (slot : Fin u × Fin (n+1) ↪ Fin d) (b : Fin u) (l : Fin d) : ℂ :=
  if ∃ j,slot (b,j)=l then 1 else 0

theorem place_entry (slot : Fin u × Fin (n+1) ↪ Fin d) (b c : Fin u) (t : Fin (n+1)) :
    place slot c (slot (b,t))=if c=b then 1 else 0 := by
  have h : (∃ j,slot (c,j)=slot (b,t)) ↔ c=b := by
    constructor
    · rintro ⟨j,hj⟩
      exact congrArg Prod.fst (slot.injective hj)
    · rintro rfl
      exact ⟨t,rfl⟩
  simp only [place,h]

def Routed (chan : Fin a × Fin n ↪ Fin g)
    (L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ) : Prop :=
  ∀ i j k q,blocks (L i) (chan (j,k)) q=if i=k ∧ j=q then 1 else 0

set_option maxHeartbeats 1400000 in
theorem separated_rank
    (chan : Fin a × Fin n ↪ Fin g) (slot : Fin u × Fin (n+1) ↪ Fin d)
    (L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ) (hL : Routed chan L)
    (lam : Fin n → ℂ) (hi : Function.Injective lam) (hn : ∀ i,lam i≠0)
    (x : Fin u → Fin 4 → ℂ) (z : Fin d → ℂ)
    (hx : Function.Injective (TriangularRightChart.nodes x z))
    (hl : ∀ r i,TriangularRightChart.nodes x z r ≠ lam i) :
    a*n*u ≤ (rectMatrix (fun i => blocks (L i))
      (fun i => explicitRight x z (place slot) (lam i))).rank := by
  unfold Routed at hL
  let N := rectMatrix (fun i => blocks (L i)) (fun i => explicitRight x z (place slot) (lam i))
  let sel : (Fin a × Fin n) × Fin u → Fin g × Fin u := fun r => (chan r.1,r.2)
  let S := N.submatrix sel id
  let f (b : Fin u) := Lagrange.nodal Finset.univ (x b)
  have hfl (b i) : (f b).eval (lam i) ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro t _
    exact (hl (TriangularRightChart.highNode b t) i).symm
  have hfz (b l) : (f b).eval (z l) ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro t _ he
    have e : TriangularRightChart.lowNode (B:=Fin u) l = TriangularRightChart.highNode b t := hx he
    cases e
  have hz : Function.Injective z := by
    intro i j he
    have e : TriangularRightChart.lowNode (B:=Fin u) i = TriangularRightChart.lowNode j := hx he
    exact Sum.inr.inj (congrArg (fun p : TriangularRightChart.Nodes (Fin u) (Fin d) => p.1) e)
  have hentry (j q : Fin a) (i : Fin n) (c b : Fin u) (t : Fin (n+1)) :
      S ((j,i),c) (q,slot (b,t)) =
        if j=q then if c=b then
          lam i*(f b).eval (z (slot (b,t))) /
            ((z (slot (b,t))-lam i)*(f b).eval (lam i)) else 0 else 0 := by
    by_cases hj : j=q
    · subst q
      by_cases hbc : c=b
      · subst c
        simp [S,N,sel,rectMatrix,hL,explicitRight,place_entry,f]
      · simp [S,N,sel,rectMatrix,hL,explicitRight,place_entry,hbc]
    · simp [S,N,sel,rectMatrix,hL,hj]
  have hrow : LinearIndependent ℂ S.row := by
    rw [Fintype.linearIndependent_iff]
    intro v hv r
    rcases r with ⟨⟨q,k⟩,b⟩
    let y := fun j => z (slot (b,j))
    have hy : Function.Injective y := by
      intro i j h
      exact congrArg Prod.snd (slot.injective (hz h))
    have hyl (i j) : lam i ≠ y j := (hl (TriangularRightChart.lowNode (slot (b,j))) i).symm
    let w (i) := -(v ((q,i),b)*lam i/(f b).eval (lam i))
    have he (t : Fin (n+1)) : (0:ℂ)+∑ i,w i*(lam i-y t)⁻¹=0 := by
      have h := congrFun hv (q,slot (b,t))
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row,Pi.zero_apply,
        Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single q] at h
      rotate_left
      · intro j _ hj; simp [hentry,hj]
      · simp
      simp [hentry,mul_ite] at h
      rw [zero_add]
      apply (mul_eq_zero.mp (show (∑ i,w i*(lam i-y t)⁻¹)*(f b).eval (y t)=0 by
        rw [Finset.sum_mul]
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold w y
        rw [← neg_sub (lam i) (z (slot (b,t)))]
        simp only [div_eq_mul_inv,mul_inv,inv_neg]
        ring)).resolve_right (hfz b (slot (b,t)))
    have h := (PoleInterpolation.constant_residues_zero lam y hi hy hyl (by simp) 0 w he).2 k
    simp only [w,neg_eq_zero,div_eq_zero_iff,mul_eq_zero,hn,hfl,or_false] at h
    exact h
  have h := Matrix.rank_submatrix_le N sel id
  change S.rank ≤ _ at h
  rw [hrow.rank_matrix] at h
  simpa only [Fintype.card_prod,Fintype.card_fin] using h

end
end ResearchVerification.Friedland.RectH2.PoleCompression
