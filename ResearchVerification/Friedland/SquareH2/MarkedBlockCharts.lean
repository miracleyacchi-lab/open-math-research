import ResearchVerification.Friedland.SquareH2.AffineRowRankChart
import ResearchVerification.Friedland.PairOwnConormal

/-! The marked square of an actual two-plane contraction is a
block diagonal matrix in its equal-slope fibers. The dimension of
its rank-c stratum is at most (2G-1)c when every fiber has size <=G.
Here we use the exact independent affine row-basis variables in
each block. No assumption that the whole marked matrix is generic
inside the carrier is required. -/

namespace ResearchVerification.Friedland.SquareH2.MarkedBlockCharts

open MvPolynomial Matrix
open scoped BigOperators Classical

variable {S : Type} {T : S → Type}

section Rank

variable [Fintype S] [∀ s,Fintype (T s)]

/-- Rank of the actual dependent block diagonal equals the sum
of the ranks. Construct actual left and right inverses for its
row factorizations, including the rank-zero blocks. -/
theorem rank_eq (M : ∀ s,Matrix (T s) (T s) ℂ) :
    (Matrix.blockDiagonal' M).rank=∑ s,(M s).rank := by
  classical
  choose e A B hfac hA hB using fun s => RowRankCharts.row_factor (M s)
  let C (s : S) : Matrix (T s) (Fin (M s).rank) ℂ := A s
  let D (s : S) : Matrix (Fin (M s).rank) (T s) ℂ := B s
  have hCD (s : S) : M s=C s*D s := by
    ext i j
    exact hfac s i j
  let L (s : S) : Matrix (Fin (M s).rank) (T s) ℂ :=
    fun i j => if j=e s i then 1 else 0
  have hLC (s : S) : L s*C s=1 := by
    ext i j
    change (∑ a : T s,(if a=e s i then (1:ℂ) else 0)*A s a j)=_
    rw [Finset.sum_eq_single (e s i)]
    · simpa only [if_true,one_mul,Matrix.one_apply] using hA s i j
    · intro a _ ha
      simp [ha]
    · simp
  have hD (s : S) : (D s).rank=Fintype.card (Fin (M s).rank) := by
    apply le_antisymm (D s).rank_le_card_height
    rw [Fintype.card_fin]
    have hh : (M s).rank=(C s*D s).rank := congrArg Matrix.rank (hCD s)
    exact hh.le.trans (Matrix.rank_mul_le_right _ _)
  choose R hDR using fun s => AffineRowRankChart.right_inverse (D s) (hD s)
  let C₀ := Matrix.blockDiagonal' C
  let D₀ := Matrix.blockDiagonal' D
  let L₀ := Matrix.blockDiagonal' L
  let R₀ := Matrix.blockDiagonal' R
  have hM : Matrix.blockDiagonal' M=C₀*D₀ := by
    rw [← Matrix.blockDiagonal'_mul]
    congr 1
    funext s
    exact hCD s
  have hL : L₀*C₀=1 := by
    rw [← Matrix.blockDiagonal'_mul]
    apply Matrix.ext
    rintro ⟨s,i⟩ ⟨t,j⟩
    by_cases hst : s=t
    · subst t
      rw [Matrix.blockDiagonal'_apply_eq]
      have hentry := congrFun (congrFun (hLC s) i) j
      simpa [Matrix.one_apply] using hentry
    · rw [Matrix.blockDiagonal'_apply_ne (fun b => L b*C b) i j hst]
      have hne : (⟨s,i⟩ : Σ b,Fin (M b).rank) ≠ ⟨t,j⟩ :=
        fun h => hst (congrArg Sigma.fst h)
      rw [Matrix.one_apply,if_neg hne]
  have hR : D₀*R₀=1 := by
    rw [← Matrix.blockDiagonal'_mul]
    apply Matrix.ext
    rintro ⟨s,i⟩ ⟨t,j⟩
    by_cases hst : s=t
    · subst t
      rw [Matrix.blockDiagonal'_apply_eq]
      change (D s*R s) i j =
        (1 : Matrix (Σ b,Fin (M b).rank) (Σ b,Fin (M b).rank) ℂ) ⟨s,i⟩ ⟨s,j⟩
      rw [hDR s]
      by_cases hij : i=j
      · subst j
        simp [Matrix.one_apply]
      · have hne : (⟨s,i⟩ : Σ b,Fin (M b).rank) ≠ ⟨s,j⟩ := by
          intro H
          exact hij (Sigma.mk.inj_iff.mp H).2.eq
        simp [Matrix.one_apply,hij,hne]
    · rw [Matrix.blockDiagonal'_apply_ne (fun b => D b*R b) i j hst]
      have hne : (⟨s,i⟩ : Σ b,Fin (M b).rank) ≠ ⟨t,j⟩ :=
        fun h => hst (congrArg Sigma.fst h)
      rw [Matrix.one_apply,if_neg hne]
  have hI : L₀*(Matrix.blockDiagonal' M)*R₀=1 := by
    rw [hM,← Matrix.mul_assoc L₀ C₀ D₀,hL,Matrix.one_mul,hR]
  apply le_antisymm
  · have H := (Matrix.rank_mul_le_left C₀ D₀).trans C₀.rank_le_card_width
    rw [← hM,Fintype.card_sigma] at H
    simpa only [Fintype.card_fin] using H
  · have H := (Matrix.rank_mul_le_left (L₀*Matrix.blockDiagonal' M) R₀).trans
      (Matrix.rank_mul_le_right L₀ (Matrix.blockDiagonal' M))
    rw [hI,Matrix.rank_one,Fintype.card_sigma] at H
    simpa only [Fintype.card_fin] using H

end Rank

abbrev Pattern (h : S → ℕ) := ∀ s,Fin (h s) ↪ T s

abbrev Param {h : S → ℕ} (e : Pattern (T:=T) h) :=
  Σ s,AffineRowRankChart.Param (J:=T s) (e s)

noncomputable def localChart {h : S → ℕ} (e : Pattern (T:=T) h)
    (s : S) : Matrix (T s) (T s) (MvPolynomial (Param e) ℂ) :=
  fun i j => rename (Sigma.mk s) (AffineRowRankChart.chart (e s) i j)

noncomputable def chart {h : S → ℕ} (e : Pattern (T:=T) h) :
    Matrix (Σ s,T s) (Σ s,T s) (MvPolynomial (Param e) ℂ) :=
  Matrix.blockDiagonal' (localChart e)

theorem chart_diag {h : S → ℕ} (e : Pattern (T:=T) h) (s : S) (i j : T s) :
    chart e ⟨s,i⟩ ⟨s,j⟩=rename (Sigma.mk s) (AffineRowRankChart.chart (e s) i j) := by
  classical
  exact Matrix.blockDiagonal'_apply_eq (localChart e) s i j

theorem chart_off {h : S → ℕ} (e : Pattern (T:=T) h)
    (s t : S) (i : T s) (j : T t) (hne : s ≠ t) :
    chart e ⟨s,i⟩ ⟨t,j⟩=0 := by
  classical
  exact Matrix.blockDiagonal'_apply_ne (localChart e) i j hne

/-- Cover the actual marked matrix, with its actual block ranks. -/
theorem covers [Fintype S] [∀ s,Fintype (T s)]
    (M : ∀ s,Matrix (T s) (T s) ℂ) :
    ∃ (e : Pattern (T:=T) (fun s => (M s).rank)) (u : Param e → ℂ),
      ∀ i j,eval u (chart e i j)=Matrix.blockDiagonal' M i j := by
  classical
  choose e x hx using fun s => AffineRowRankChart.covers (M s)
  let u : Param e → ℂ := fun a => x a.1 a.2
  refine ⟨e,u,?_⟩
  rintro ⟨s,i⟩ ⟨t,j⟩
  by_cases h : s=t
  · subst t
    rw [chart_diag,Matrix.blockDiagonal'_apply_eq,eval_rename]
    exact hx s i j
  · rw [chart_off e s t i j h,map_zero,Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- The actual block ranks give the sharp coarse carrier bound,
with no division by zero when a slope group is empty. -/
theorem card_bound [Fintype S] [∀ s,Fintype (T s)]
    {h : S → ℕ} (e : Pattern (T:=T) h) (G : ℕ)
    (hG : ∀ s,Fintype.card (T s) ≤ G) :
    Nat.card (Param e) ≤ (2*G-1)*(∑ s,h s) := by
  classical
  have he (s : S) : h s ≤ Fintype.card (T s) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (e s) (e s).injective
  have hcard (s : S) :
      Nat.card (AffineRowRankChart.Param (J:=T s) (e s)) ≤ (2*G-1)*h s := by
    rw [AffineRowRankChart.card_param]
    by_cases hz : h s=0
    · simp [hz]
    · have H : Fintype.card (T s)+Fintype.card (T s)-h s ≤ 2*G-1 := by
        have h₁ := hG s
        omega
      rw [mul_comm (2*G-1)]
      exact Nat.mul_le_mul_left _ H
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ s,(2*G-1)*h s := Finset.sum_le_sum (fun s _ => hcard s)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- In the normalized own conormal, every scalar contraction
vanishes between different slopes and on the marked diagonal. -/
theorem different_slope_zero {I U : Type} (t : I → ℂ)
    (F : PairOwnConormal.Tensor I U)
    (hF : PairOwnConormal.Conditions t F) (a : Fin 2 → ℂ)
    (i j : I) (hij : t i ≠ t j) :
    (∑ l,a l*F (l,.inl i,.inl j))=0 := by
  have h1 : (t i-t j)*F (1,.inl i,.inl j)=0 := by
    linear_combination hF.2.1 i (.inl j)-hF.2.2 (.inl i) j
  have hz : F (1,.inl i,.inl j)=0 :=
    (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hij)
  have h0 := hF.2.1 i (.inl j)
  rw [hz,mul_zero,add_zero] at h0
  simp [Fin.sum_univ_two,hz,h0]

theorem marked_diagonal_zero {I U : Type} (t : I → ℂ)
    (F : PairOwnConormal.Tensor I U)
    (hF : PairOwnConormal.Conditions t F) (a : Fin 2 → ℂ) (i : I) :
    (∑ l,a l*F (l,.inl i,.inl i))=0 := by
  simp [hF.1]

#print axioms rank_eq
#print axioms covers
#print axioms card_bound
#print axioms different_slope_zero

end ResearchVerification.Friedland.SquareH2.MarkedBlockCharts
