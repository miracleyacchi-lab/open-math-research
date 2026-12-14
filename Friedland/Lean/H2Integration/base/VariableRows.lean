import OuterRange

namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments AlignedSingleProduct ActualSupportRank
  ActualGenericCompletion PolynomialRightChart
open scoped BigOperators
noncomputable section
variable {a g u d n : ℕ}

abbrev Sites {u : ℕ} (cnt : Fin u → ℕ) := Σ b,Fin (cnt b)

def alloc {cnt : Fin u → ℕ} (slot : Sites cnt ↪ Fin d) (b : Fin u) (l : Fin d) : ℂ :=
  if ∃ j,slot ⟨b,j⟩=l then 1 else 0

theorem alloc_entry {cnt : Fin u → ℕ} (slot : Sites cnt ↪ Fin d) (b c : Fin u) (t : Fin (cnt b)) :
    alloc slot c (slot ⟨b,t⟩)=if c=b then 1 else 0 := by
  have h : (∃ j,slot ⟨c,j⟩=slot ⟨b,t⟩) ↔ c=b := by
    constructor
    · rintro ⟨j,hj⟩
      exact congrArg Sigma.fst (slot.injective hj)
    · rintro rfl
      exact ⟨t,rfl⟩
  simp only [alloc,h]

abbrev VariableIndex (a : ℕ) {u : ℕ} (cnt : Fin u → ℕ) :=
  Σ b, Fin a × Fin (cnt b)
def restricted {cnt : Fin u → ℕ} (h : ∀ b,cnt b≤n) (a : ℕ)
    (N : Fin n → Matrix (Fin d) (Fin u) ℂ) :=
  (allRows a n N).submatrix (fun r : VariableIndex a cnt =>
    ((r.2.1,Fin.castLE (h r.1) r.2.2),r.1)) id

set_option maxHeartbeats 1800000 in
theorem variable_rows {a : ℕ} {cnt : Fin u → ℕ} (h : ∀ b,cnt b≤n)
    (slot : Sites cnt ↪ Fin d)
    (lam : Fin n → ℂ) (hi : Function.Injective lam) (hn : ∀ i,lam i≠0)
    (x : Fin u → Fin 4 → ℂ) (z : Fin d → ℂ)
    (hx : Function.Injective (TriangularRightChart.nodes x z))
    (hl : ∀ r i,TriangularRightChart.nodes x z r ≠ lam i) :
    LinearIndependent ℂ (restricted h a (fun i => explicitRight x z (alloc slot) (lam i))).row := by
  let S := restricted h a (fun i => explicitRight x z (alloc slot) (lam i))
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

  have hentry (j q : Fin a) (c b : Fin u) (i : Fin (cnt c)) (t : Fin (cnt b)) :
      S ⟨c,j,i⟩ (q,slot ⟨b,t⟩) =
        if j=q then if c=b then
          lam (Fin.castLE (h c) i)*(f b).eval (z (slot ⟨b,t⟩)) /
            ((z (slot ⟨b,t⟩)-lam (Fin.castLE (h c) i))*
              (f b).eval (lam (Fin.castLE (h c) i))) else 0 else 0 := by
    by_cases hj : j=q
    · subst q
      by_cases hbc : c=b
      · subst c
        simp [S,restricted,allRows,rectMatrix,explicitRight,alloc_entry,f]
      · simp [S,restricted,allRows,rectMatrix,explicitRight,alloc_entry,hbc]
    · simp [S,restricted,allRows,rectMatrix,hj]
  change LinearIndependent ℂ S.row
  rw [Fintype.linearIndependent_iff]
  intro v hv r
  rcases r with ⟨b,q,k⟩
  let y := fun j => z (slot ⟨b,j⟩)
  let l := fun i : Fin (cnt b) => lam (Fin.castLE (h b) i)
  have hy : Function.Injective y := by
    intro i j he
    have hs : (⟨b,i⟩ : Sites cnt)=⟨b,j⟩ := slot.injective (hz he)
    exact Fin.ext (congrArg (fun w : Sites cnt => w.2.val) hs)
  have hli : Function.Injective l := by
    intro i j he
    exact Fin.ext (congrArg (fun i : Fin n => i.val) (hi he))
  have hyl (i j) : l i ≠ y j := (hl (TriangularRightChart.lowNode (slot ⟨b,j⟩)) _).symm
  let w (i) := -(v ⟨b,q,i⟩*l i/(f b).eval (l i))
  have he (t : Fin (cnt b)) : (0:ℂ)+∑ i,w i*(l i-y t)⁻¹=0 := by
    have hh := congrFun hv (q,slot ⟨b,t⟩)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row,Pi.zero_apply,
      Fintype.sum_sigma,Fintype.sum_prod_type] at hh
    rw [Finset.sum_eq_single b] at hh
    rotate_left
    · intro c _ hcb
      simp [hentry,hcb]
    · simp
    rw [Finset.sum_eq_single q] at hh
    rotate_left
    · intro j _ hj; simp [hentry,hj]
    · simp
    simp only [hentry,if_true] at hh
    rw [zero_add]
    apply (mul_eq_zero.mp (show (∑ i,w i*(l i-y t)⁻¹)*(f b).eval (y t)=0 by
      rw [Finset.sum_mul]
      refine Eq.trans ?_ hh
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold w y l
      rw [← neg_sub (lam (Fin.castLE (h b) i)) (z (slot ⟨b,t⟩))]
      simp only [div_eq_mul_inv,mul_inv,inv_neg]
      ring)).resolve_right (hfz b (slot ⟨b,t⟩))
  have ht := PoleInterpolation.residues_unique l y hli hy hyl (by simp) w he k
  simp only [w,l,neg_eq_zero,div_eq_zero_iff,mul_eq_zero,hn,hfl,or_false] at ht
  exact ht
end
end ResearchVerification.Friedland.RectH2.PoleCompression
