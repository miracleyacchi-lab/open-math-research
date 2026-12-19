import CoreFanHigherChartScale436
import CoreFanHigherIntrinsicReader434

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap
open scoped BigOperators
noncomputable section

theorem higherRationalRecord437 {σ H O V S κ : Type}
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype V] [DecidableEq V]
    (A : H → Matrix O V (MvPolynomial σ ℂ)) (D : MvPolynomial σ ℂ)
    (Ns : S → MvPolynomial σ ℂ)
    (F : FanPrivate344 H O V) (P : H → Matrix V O ℂ)
    (hP : ∀ j, P j*F j=1)
    (E : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ)) :
    ∃ den : MvPolynomial σ ℂ, ∃ num : (S ⊕ κ) → MvPolynomial σ ℂ,
      (∀ z, eval z den≠0 ↔ eval z D≠0 ∧ ∀ i, (P i*(A i).map (eval z)).det≠0) ∧
      ∀ z, eval z den≠0 →
        (fun j => eval z (num j) / eval z den) =
          Sum.elim (fun j => eval z (Ns j) / eval z D)
            (E (higherPhysicalGraph431 F (fun i => (eval z D)⁻¹ • (A i).map (eval z)) P)) := by
  classical
  let T (i : H) := (P i).map C * A i
  let d (i : H) := (T i).det
  let den := D * ∏ i : H, d i
  let G (i : H × O × V) :=
    (((1-F i.1*P i.1 : Matrix O O ℂ).map C * A i.1 * (T i.1).adjugate :
      Matrix O V (MvPolynomial σ ℂ)) i.2.1 i.2.2) *
      (D * ∏ j ∈ Finset.univ.erase i.1, d j)
  let reader := higherIntrinsicReader434 F P E
  let n (k : κ) := ∑ i : H × O × V, C (LinearMap.toMatrix' reader k i) * G i
  have hd (z : σ→ℂ) (i : H) : eval z (d i)=(P i*(A i).map (eval z)).det := by
    change eval z (T i).det = _
    rw [(eval z).map_det]
    change (((P i).map C * A i).map (eval z)).det=_
    have hP : ((P i).map C).map (eval z) = P i := by ext a b; simp
    rw [Matrix.map_mul,hP]
  have hden (z : σ→ℂ) : eval z den≠0 ↔ eval z D≠0 ∧ ∀ i, (P i*(A i).map (eval z)).det≠0 := by
    unfold den
    rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
    simp [hd]
  refine ⟨den,Sum.elim (fun j => Ns j * ∏ i : H,d i) n,hden,?_⟩
  intro z hz
  have hzD := ((hden z).mp hz).1
  have hZd := ((hden z).mp hz).2
  let g := higherPhysicalGraph431 F (fun i => (eval z D)⁻¹ • (A i).map (eval z)) P
  have heG (i : H × O × V) : eval z (G i) = eval z den * g.val i.1 i.2.1 i.2.2 := by
    rcases i with ⟨i,a,b⟩
    have hdi : eval z (d i)≠0 := by rw [hd]; exact hZd i
    have hNum := (higherChartEval359 (1-F i*P i) (P i) (A i) z a b).2
    rw [←(higherChart_scale436 (1-F i*P i) (P i) ((A i).map (eval z)) _ (inv_ne_zero hzD)).1] at hNum
    rw [←higherPhysicalGraph_val431 F (fun j => (eval z D)⁻¹ • (A j).map (eval z)) P i] at hNum
    have hDen : d i * (∏ j ∈ Finset.univ.erase i,d j) = ∏ j : H,d j :=
      Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
    have hh := (div_eq_iff hdi).mp hNum
    dsimp only [G]
    rw [map_mul,hh,mul_assoc,←map_mul,show d i*(D*∏ j ∈ Finset.univ.erase i,d j)=den by
      rw [mul_left_comm,hDen]]
    ring
  funext j
  rcases j with j|j
  · change eval z (Ns j*∏ i : H,d i)/eval z den = eval z (Ns j)/eval z D
    unfold den
    rw [map_mul,map_mul]
    exact mul_div_mul_right _ _ (right_ne_zero_of_mul (by simpa only [den,map_mul] using hz))
  · change eval z (n j)/eval z den=E g j
    have hg : reader (fun i => g.val i.1 i.2.1 i.2.2)=E g := by
      exact higherIntrinsicReader_exact434 F P E hP g
    apply (div_eq_iff hz).mpr
    rw [←hg]
    unfold n
    simp only [map_sum,map_mul,eval_C,heG]
    rw [show reader (fun i => g.val i.1 i.2.1 i.2.2) =
      (LinearMap.toMatrix' reader).mulVec (fun i => g.val i.1 i.2.1 i.2.2) by
        exact (DFunLike.congr_fun (Matrix.toLin'_toMatrix' reader) _).symm]
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

#print axioms higherRationalRecord437
end
end RectangularH3.FortyEight.SmallWide
