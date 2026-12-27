import U4OriginalV24SharpRankMatrixProjectivePolynomialChartDec27
import PaperTruePairPolynomialChartP60
import PaperFiniteAffineImageP60
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
/-- Precise th90/§6.136 bound, including the lost overall scale. Actual
(r) original marked pairs simultaneously exclude every nonzero matrix
of rank ≤h, not a chart-specific set or a point-dependent choice. -/
theorem v24_original_all_pairs_exclude_every_actual_matrix_of_rank_at_most_h_on_one_generic_open_dec27
    {a b r h : ℕ} (ha : 0<a) (hb : 0<b)
    (hA : h≤a) (hB : h≤b) (hr : h*(a+b-h)≤r) :
    Contact.Generic (fun z : PaperPairOnly2135 a b r→ℂ =>
      ∀ A : Matrix (Fin a) (Fin b) ℂ, A.rank≤h →
        (∀ k : Fin r,(∑ j,(∑ i,A i j*z (.inl (k,i)))*z (.inr (k,j)))=0) →
        A=0) := by
  classical
  let J:=PaperPairOnly2135 a b r
  let B:=V24RankChartDec27 a b h × Fin b × (Fin r→Fin a⊕Fin b)
  let I (d : B) := V24RankParamsDec27 d.1 ⊕ (Σk:Fin r,paperPointFreeP60 (d.2.2 k))
  let D (d : B) (i : Fin a) (j : Fin b) : MvPolynomial (I d) ℂ :=
      v24RankProjectiveEntryDec27 d.1 (fun t=>X (.inl t)) i j
  let mark (d : B) (k : Fin r) : Fin a⊕Fin b→MvPolynomial (I d) ℂ:=
    paperPivotPairP60 (D d) d.2.1 (d.2.2 k) (fun t=>X (.inr ⟨k,t⟩))
  let map (d : B) : J→MvPolynomial (I d) ℂ :=
    Sum.elim (fun ki=>mark d ki.1 (.inl ki.2)) (fun kj=>mark d kj.1 (.inr kj.2))
  have cn (s : Fin a⊕Fin b) : Fintype.card (paperPointFreeP60 s)=a+b-1 := by
    cases s with
    | inl i =>
      change Fintype.card ({k : Fin a // k≠i}⊕Fin b)=_
      rw [Fintype.card_sum,Fintype.card_subtype_compl (fun k:Fin a=>k=i),Fintype.card_subtype_eq,Fintype.card_fin,Fintype.card_fin];omega
    | inr j =>
      change Fintype.card (Fin a⊕{k : Fin b // k≠j})=_
      rw [Fintype.card_sum,Fintype.card_subtype_compl (fun k:Fin b=>k=j),Fintype.card_subtype_eq,Fintype.card_fin,Fintype.card_fin];omega
  have H (d : B) : Fintype.card (I d)<Fintype.card J := by
    have jh : d.1.1.1≤h := by have z:=d.1.1.isLt;omega
    let j:=d.1.1.1
    have eq1 : a+b-j = (a+b-h)+(h-j) := by omega
    have eq2 : j+(h-j)=h := Nat.add_sub_of_le jh
    have mn : j*(a+b-j)≤h*(a+b-h) := by
      rw [eq1,Nat.mul_add]
      calc j*(a+b-h)+j*(h-j)
           ≤ j*(a+b-h)+(a+b-h)*(h-j) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = (j+(h-j))*(a+b-h) := by ring
        _ = h*(a+b-h) := by rw [eq2]
    have sz := v24_rank_projective_chart_card_dec27 d.1
    have np : Fintype.card (V24RankParamsDec27 d.1)<r := by
      change Fintype.card (V24RankParamsDec27 d.1)+1=j*(a+b-j) at sz
      omega
    dsimp only [I,J,PaperPairOnly2135]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,
      cn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have he : r*(a+b-1)+r=r*a+r*b:=by
      have hd : a+b-1+1=a+b := by omega
      calc r*(a+b-1)+r=r*(a+b-1+1):=by ring
           _=r*a+r*b:=by rw [hd];ring
    change Fintype.card (V24RankParamsDec27 d.1)+r*(a+b-1)<r*a+r*b
    omega
  obtain ⟨q,hq,cover⟩:=paper_small_finite_chart_union_p60 I H map
  refine ⟨q,hq,?_⟩
  intro z hz A Arhz pair
  by_contra nz
  obtain ⟨m,v,α,αnz,act⟩:=v24_original_every_nonzero_low_rank_matrix_has_one_sharp_projective_polynomial_chart_dec27 A Arhz nz
  let F (i : Fin a) (j : Fin b) := v24RankProjectiveEntryDec27 m v i j
  have Fentry : ∃ i j,F i j≠0 := by
    by_contra! all
    apply nz
    ext i j
    have e : A i j / α = 0 := (act i j).symm.trans (all i j)
    exact (div_eq_zero_iff.mp e).resolve_right αnz
  obtain ⟨i,j,bad⟩:=Fentry
  let x (k : Fin r) (i : Fin a):=z (.inl (k,i))
  let y (k : Fin r) (j : Fin b):=z (.inr (k,j))
  have zpair (k : Fin r) : (∑ j,(∑ i,F i j*x k i)*y k j)=0 := by
    have eq : ∑ j,(∑ i,F i j*x k i)*y k j =
        (∑ j,(∑ i,A i j*x k i)*y k j)/α := by
      change (∑ j,(∑ i,v24RankProjectiveEntryDec27 m v i j*x k i)*y k j)=_
      simp only [act,div_mul_eq_mul_div,←Finset.sum_div]
    rw [eq,pair k,zero_div]
  choose s w hw using fun k=>paper_actual_zero_pair_chart_p60 F i j bad (x k) (y k) (zpair k)
  let d : B := (m,j,s)
  let inputs : I d→ℂ := Sum.elim v (fun kw=>w kw.1 kw.2)
  have df (i' : Fin a) (j' : Fin b) : eval inputs (D d i' j')=F i' j':=by
     simpa only [D,F,d,inputs,eval_X,Sum.elim_inl] using
       v24_rank_projective_polynomial_map_dec27 (eval inputs) m
         (fun t=>X (.inl t)) i' j'
  have read (k : Fin r) (t : Fin a⊕Fin b) : eval inputs (mark d k t)=(Sum.elim (x k) (y k)) t := by
    have hh:=paper_pivot_pair_natural_p60 (eval inputs) (D d) d.2.1 (d.2.2 k) (fun h=>X (.inr ⟨k,h⟩)) t
    change eval inputs (mark d k t)=_ at hh
    simp only [df,eval_X] at hh
    exact hh.trans (congrFun (hw k) t)
  have ex : (fun m=>eval inputs (map d m))=z := by
    funext m
    rcases m with ⟨k,i'⟩|⟨k,j'⟩
    · exact read k (.inl i')
    · exact read k (.inr j')
  exact hz (ex ▸ cover d inputs)

#print axioms v24_original_all_pairs_exclude_every_actual_matrix_of_rank_at_most_h_on_one_generic_open_dec27
end
end RectangularH3.PaperPencil
