import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.CardEmbedding
namespace RectangularH3.PaperPencil
open Matrix Module Submodule
open scoped BigOperators
noncomputable section

/-- Actual-column pivot labels, with a single specified nonzero coefficient
in the left factor. The right factor has identity on all pivot columns. -/
abbrev V24RankChartDec27 (a b h : ℕ) :=
  Σ j : Fin (h+1), (Fin j.1 ↪ Fin b) × (Fin a × Fin j.1)

def V24RankParamsDec27 {a b h : ℕ} (d : V24RankChartDec27 a b h) : Type :=
  {p : Fin a × Fin d.1.1 // p ≠ d.2.2} ⊕
  (Fin d.1.1 × {y : Fin b // y ∉ Set.range d.2.1})

instance {a b h : ℕ} (d : V24RankChartDec27 a b h) :
    Fintype (V24RankParamsDec27 d) := by
  classical
  unfold V24RankParamsDec27
  infer_instance

/-- No rational denominator in this chart: normalize one actual nonzero
entry of the left factor and keep pivot columns of the right factor as an
identity. The scale of the original annihilating bilinear form is immaterial. -/
def v24RankProjectiveEntryDec27 {K : Type} [CommRing K] {a b h : ℕ}
    (d : V24RankChartDec27 a b h) (v : V24RankParamsDec27 d → K)
    (x : Fin a) (y : Fin b) : K := by
  classical
  exact ∑ i : Fin d.1.1,
    (if e : (x,i) = d.2.2 then 1 else v (.inl ⟨(x,i),e⟩)) *
    (if hy : y ∈ Set.range d.2.1 then
      if d.2.1 i = y then 1 else 0
     else v (.inr (i,⟨y,hy⟩)))

theorem v24_rank_projective_polynomial_map_dec27 {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {a b h : ℕ} (d : V24RankChartDec27 a b h)
    (v : V24RankParamsDec27 d → K) (x : Fin a) (y : Fin b) :
    f (v24RankProjectiveEntryDec27 d v x y) =
      v24RankProjectiveEntryDec27 d (fun i=>f (v i)) x y := by
  classical
  unfold v24RankProjectiveEntryDec27
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  split_ifs <;> simp

theorem v24_rank_projective_chart_card_dec27 {a b h : ℕ}
    (d : V24RankChartDec27 a b h) :
    Fintype.card (V24RankParamsDec27 d) + 1 =
      d.1.1*(a+b-d.1.1) := by
  classical
  let j := d.1.1
  have jb : j ≤ b := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective d.2.1 d.2.1.injective
  have jp : 0 < j := d.2.2.2.isLt
  have ap : 0 < a := d.2.2.1.isLt
  have ppos : 0 < a*j := Nat.mul_pos ap jp
  unfold V24RankParamsDec27
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_subtype_compl
       (fun p : Fin a × Fin j => p=d.2.2),Fintype.card_subtype_eq,
       Fintype.card_prod,Fintype.card_subtype_compl
       (fun y : Fin b => y ∈ Set.range d.2.1)]
  rw [Fintype.card_range]
  simp only [Fintype.card_fin]
  change a*j-1 + j*(b-j)+1 = j*(a+b-j)
  have eq : a+b-j=a+(b-j):=by omega
  rw [eq,Nat.mul_add]
  have hm:a*j=j*a:=Nat.mul_comm _ _
  omega

/-- Exact §6.76 projective chart extracted from the actual rank of the
original matrix, not an unrestricted low-rank supplier or a dimension axiom. -/
theorem v24_original_every_nonzero_low_rank_matrix_has_one_sharp_projective_polynomial_chart_dec27
    {a b h : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (hr : A.rank ≤ h) (nz : A ≠ 0) :
    ∃ d : V24RankChartDec27 a b h, ∃ v : V24RankParamsDec27 d → ℂ,
      ∃ α : ℂ, α ≠ 0 ∧ ∀ i j,
        v24RankProjectiveEntryDec27 d v i j = A i j / α := by
  classical
  let k:=A.rank
  have hd : finrank ℂ (Submodule.span ℂ (Set.range A.col))=k :=
    A.rank_eq_finrank_span_cols.symm
  have hs : ∃ w : Fin k → Fin a → ℂ,
      (∀ i,w i ∈ Set.range A.col) ∧
      Submodule.span ℂ (Set.range w)=Submodule.span ℂ (Set.range A.col) ∧
      LinearIndependent ℂ w := by
    rw [←hd]
    exact Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range A.col)
  obtain ⟨w,hw,hsp,hind⟩:=hs
  choose cols hcols using hw
  have ci : Function.Injective cols := by
    intro i j eq
    apply hind.injective
    rw [← hcols i, ← hcols j,eq]
  let col : Fin k ↪ Fin b := ⟨cols,ci⟩
  have hcoeff (y:Fin b) : ∃ coeff : Fin k → ℂ, ∑ i,coeff i • w i=A.col y := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [hsp]
    exact Submodule.subset_span ⟨y,rfl⟩
  choose coeff hc using hcoeff
  have hx : ∃ p : Fin a × Fin k, w p.2 p.1 ≠ 0 := by
    by_contra! bad
    apply nz
    ext i y
    have wb (i : Fin a) (j : Fin k) : w j i=0:=bad (i,j)
    have hh:=congrFun (hc y) i
    simpa only [Finset.sum_apply,Pi.smul_apply,wb,smul_zero,Finset.sum_const_zero,
      Matrix.col_apply,Matrix.zero_apply,eq_comm] using hh
  obtain ⟨p,hp⟩:=hx
  let d : V24RankChartDec27 a b h := ⟨⟨k,by omega⟩,col,p⟩
  let α := w p.2 p.1
  let v : V24RankParamsDec27 d → ℂ := Sum.elim
      (fun t=>w t.1.2 t.1.1/α) (fun t=>coeff t.2.1 t.1)
  refine ⟨d,v,α,hp,?_⟩
  intro x y
  have read (i : Fin k) :
      (if e : (x,i)=p then (1:ℂ) else w i x/α)=w i x/α := by
    split_ifs with e
    · have h1 : x=p.1 := congrArg Prod.fst e
      have h2 : i=p.2 := congrArg Prod.snd e
      rw [h1,h2];exact (div_self hp).symm
    · rfl
  have eqcoeff : ∑ i:Fin k,w i x *
      (if y ∈ Set.range col then if col i=y then 1 else 0 else coeff y i)
      = A x y := by
    by_cases hy : y ∈ Set.range col
    · obtain ⟨j,rfl⟩:=hy
      simp only [Set.mem_range_self,if_true]
      rw [Finset.sum_eq_single j]
      · simp only [if_pos rfl,mul_one]
        exact (congrFun (hcols j) x).symm
      · intro i _ neq
        simp [show col i≠col j from fun h=>neq (col.injective h)]
      · simp
    · simp only [hy,if_false]
      have hh:=congrFun (hc y) x
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Matrix.col_apply] using hh
  unfold v24RankProjectiveEntryDec27
  change (∑ i : Fin k,
    (if e : (x,i)=p then 1 else w i x/α)*
    (if hy : y∈Set.range col then if col i=y then 1 else 0 else coeff y i))=_
  simp only [read,div_mul_eq_mul_div,←Finset.sum_div,eqcoeff]

#print axioms v24_rank_projective_polynomial_map_dec27
#print axioms v24_rank_projective_chart_card_dec27
#print axioms v24_original_every_nonzero_low_rank_matrix_has_one_sharp_projective_polynomial_chart_dec27
end
end RectangularH3.PaperPencil
