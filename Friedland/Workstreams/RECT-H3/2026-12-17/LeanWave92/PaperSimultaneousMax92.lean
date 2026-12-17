import PaperPolynomialRankGuard91
import PaperMaximalSupport92
import PaperGaleCoordinateRank84
import PaperGaleActualArc91
import Mathlib.Algebra.Polynomial.Roots

/-! Two ranks maximized on the same affine pencil can attain their maxima
together, although the two original maximizing points may be different. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial Matrix
variable {K R S U V : Type} [Field K] [Infinite K]
  [Fintype R] [Fintype S] [Fintype U] [Fintype V]

theorem simultaneous_polynomial_ranks92 (A : Matrix R S K[X]) (B : Matrix U V K[X])
    (a b : K)
    (ha : ∀ t, (A.map (evalRingHom t)).rank ≤ (A.map (evalRingHom a)).rank)
    (hb : ∀ t, (B.map (evalRingHom t)).rank ≤ (B.map (evalRingHom b)).rank) :
    ∃ t, (A.map (evalRingHom t)).rank = (A.map (evalRingHom a)).rank ∧
      (B.map (evalRingHom t)).rank = (B.map (evalRingHom b)).rank := by
  obtain ⟨d,hd,hd'⟩ := polynomial_rank_guard91 A a ha
  obtain ⟨e,he,he'⟩ := polynomial_rank_guard91 B b hb
  have d0 : d ≠ 0 := fun hn => hd (by simp [hn])
  have e0 : e ≠ 0 := fun hn => he (by simp [hn])
  have hex : ∃ t : K, (d*e).eval t ≠ 0 := by
    by_contra! h
    apply mul_ne_zero d0 e0
    exact Polynomial.funext (by simpa using h)
  obtain ⟨t,ht⟩ := hex
  rw [eval_mul,mul_ne_zero_iff] at ht
  exact ⟨t,hd' t ht.1,he' t ht.2⟩

omit [Infinite K] [Fintype R] [Fintype S] in
theorem affine_eval92 (A B : Matrix R S K) (t : K) :
    (affineMat83 A B).map (evalRingHom t) = A+t•B := by
  ext i j
  change (C (A i j) + X * C (B i j)).eval t = A i j + t * B i j
  simp only [eval_add,eval_mul,eval_C,eval_X]

variable {H I E : Type} [Fintype I] [Fintype E] [Fintype H]
  {J : I → Type} [∀ i,Fintype (J i)]

theorem max_gale_and_full_coefficient92 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i))
    (D : Matrix H I K) (hD : D.rank = Fintype.card H) :
    ∃ G : Matrix H I K, operatorMax92 L G ∧ G.rank = Fintype.card H := by
  obtain ⟨G,hG⟩ := exists_fixed_gale_max84 (H:=H) L
  let v := fun i j => (b i j : E → K)
  let A := affineMat83 (galeCoord84 v G) (galeCoord84 v (D-G))
  let B := affineMat83 G (D-G)
  have evalA (t : K) : A.map (evalRingHom t) = galeCoord84 v (G+t•(D-G)) := by
    rw [show A = affineMat83 _ _ from rfl,affine_eval92,gale_coord_affine91]
  have evalB (t : K) : B.map (evalRingHom t) = G+t•(D-G) := affine_eval92 _ _ _
  have evalA0 : A.map (evalRingHom 0) = galeCoord84 v G := by rw [evalA,zero_smul,add_zero]
  have evalB1 : B.map (evalRingHom 1) = D := by rw [evalB,one_smul,add_sub_cancel]
  have hA (t : K) : (A.map (evalRingHom t)).rank ≤ (A.map (evalRingHom 0)).rank := by
    rw [evalA,evalA0,galeCoord_rank84 L b,galeCoord_rank84 L b]
    exact hG _
  have hB (t : K) : (B.map (evalRingHom t)).rank ≤ (B.map (evalRingHom 1)).rank := by
    rw [evalB1,hD]
    exact Matrix.rank_le_card_height _
  obtain ⟨t,ht,ht'⟩ := simultaneous_polynomial_ranks92 A B 0 1 hA hB
  rw [evalA,evalA0,galeCoord_rank84 L b,galeCoord_rank84 L b] at ht
  rw [evalB,evalB1,hD] at ht'
  exact ⟨G+t•(D-G),fun Q => (hG Q).trans_eq ht.symm,ht'⟩

#print axioms simultaneous_polynomial_ranks92
#print axioms max_gale_and_full_coefficient92
end RectangularH3.Paper
