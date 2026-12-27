import U4OriginalV24SharpRankMatrixProjectivePolynomialChartDec27R2
import PaperTruePairPolynomialChartP60
import PaperFiniteAffineImageP60
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- Reuse the accepted original finite polynomial chart exclusion, now for
one actual chart in any field extension. Its polynomial relation is an
identity, not merely a sampling claim over complex points. -/
theorem v24_no_original_independent_extension_marks_can_be_generated_by_fewer_chart_coordinates_dec27
    {K E I J : Type} [Field K] [Infinite K] [Field E] [Algebra K E]
    [Fintype I] [Fintype J] (h : Fintype.card I<Fintype.card J)
    (f : J→MvPolynomial I K) (v : I→E)
    (z : J→E) (ind : AlgebraicIndependent K z)
    (read : ∀ j,MvPolynomial.eval₂ (algebraMap K E) v (f j)=z j) : False := by
  obtain ⟨q,hq,hvanish⟩ := paper_small_polynomial_chart_vanish_p60 h f
  have id : MvPolynomial.aeval f q=0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_zero]
    exact (MvPolynomial.comp_aeval_apply f (MvPolynomial.aeval w : MvPolynomial I K→ₐ[K] K) q).trans (hvanish w)
  have eval0 := congrArg (MvPolynomial.aeval v : MvPolynomial I K→ₐ[K]E) id
  rw [map_zero] at eval0
  have ex : (fun j => MvPolynomial.aeval v (f j))=z := funext read
  have rel : MvPolynomial.aeval z q=0 := by
    rw [←ex]
    exact (MvPolynomial.comp_aeval_apply f (MvPolynomial.aeval v : MvPolynomial I K→ₐ[K] E) q).symm.trans eval0
  have qzero : q=0 := (algebraicIndependent_iff.mp ind) q rel
  exact hq qzero

/-- Original §6.76 and the actual pair constraints on one independent
mark table. Applies to the fraction field of the single original whole
mark polynomial ring, so no independent literal complex points over
the already entire complex field are assumed. -/
theorem v24_original_all_independent_pairs_exclude_every_actual_matrix_of_rank_at_most_h_in_every_complex_extension_dec27
    {E : Type} [Field E] [Algebra ℂ E] {a b r h : ℕ} (ha : 0<a) (hb : 0<b)
    (hA : h≤a) (hB : h≤b) (hr : h*(a+b-h)≤r)
    (z : PaperPairOnly2135 a b r→E) (ind : AlgebraicIndependent ℂ z)
    (A : Matrix (Fin a) (Fin b) E) (Arhz : A.rank≤h)
    (pair : ∀ k : Fin r,(∑ j,(∑ i,A i j*z (.inl (k,i)))*z (.inr (k,j)))=0) :
    A=0 := by
  classical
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
  let I := V24RankParamsDec27 m ⊕ (Σk:Fin r,paperPointFreeP60 (s k))
  let J:=PaperPairOnly2135 a b r
  let D (i : Fin a) (j' : Fin b) : MvPolynomial I ℂ :=
      v24RankProjectiveEntryDec27 m (fun t=>X (.inl t)) i j'
  let mark (k : Fin r) : Fin a⊕Fin b→MvPolynomial I ℂ:=
    paperPivotPairP60 D j (s k) (fun t=>X (.inr ⟨k,t⟩))
  let chartMap : J→MvPolynomial I ℂ :=
    Sum.elim (fun ki=>mark ki.1 (.inl ki.2)) (fun kj=>mark kj.1 (.inr kj.2))
  let inputs : I→E := Sum.elim v (fun kw=>w kw.1 kw.2)
  have cn (s' : Fin a⊕Fin b) : Fintype.card (paperPointFreeP60 s')=a+b-1 := by
    cases s' with
    | inl i =>
      change Fintype.card ({k : Fin a // k≠i}⊕Fin b)=_
      rw [Fintype.card_sum,Fintype.card_subtype_compl (fun k:Fin a=>k=i),Fintype.card_subtype_eq,Fintype.card_fin,Fintype.card_fin];omega
    | inr j =>
      change Fintype.card (Fin a⊕{k : Fin b // k≠j})=_
      rw [Fintype.card_sum,Fintype.card_subtype_compl (fun k:Fin b=>k=j),Fintype.card_subtype_eq,Fintype.card_fin,Fintype.card_fin];omega
  have H : Fintype.card I<Fintype.card J := by
    let k:=m.1.1
    have kh:k≤h:=by have z:=m.1.isLt;omega
    have eq1 : a+b-k = (a+b-h)+(h-k) := by omega
    have eq2 : k+(h-k)=h := Nat.add_sub_of_le kh
    have mn : k*(a+b-k)≤h*(a+b-h) := by
      rw [eq1,Nat.mul_add]
      calc k*(a+b-h)+k*(h-k)
           ≤ k*(a+b-h)+(a+b-h)*(h-k) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = (k+(h-k))*(a+b-h) := by ring
        _ = h*(a+b-h) := by rw [eq2]
    have sz := v24_rank_projective_chart_card_dec27 m
    have np : Fintype.card (V24RankParamsDec27 m)<r := by
      change Fintype.card (V24RankParamsDec27 m)+1=k*(a+b-k) at sz
      omega
    dsimp only [I,J,PaperPairOnly2135]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,
      cn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have he : r*(a+b-1)+r=r*a+r*b:=by
      have hd : a+b-1+1=a+b := by omega
      calc r*(a+b-1)+r=r*(a+b-1+1):=by ring
           _=r*a+r*b:=by rw [hd];ring
    change Fintype.card (V24RankParamsDec27 m)+r*(a+b-1)<r*a+r*b
    omega
  let ev := MvPolynomial.eval₂Hom (algebraMap ℂ E) inputs
  have df (i' : Fin a) (j' : Fin b) : ev (D i' j')=F i' j':=by
     simpa only [D,F,ev,inputs,eval₂Hom_X',Sum.elim_inl] using
       v24_rank_projective_polynomial_map_dec27 ev m (fun t=>X (.inl t)) i' j'
  have read (k : Fin r) (t : Fin a⊕Fin b) : ev (mark k t)=(Sum.elim (x k) (y k)) t := by
    have hh:=paper_pivot_pair_natural_p60 ev D j (s k) (fun h=>X (.inr ⟨k,h⟩)) t
    change ev (mark k t)=_ at hh
    simp only [df,ev,eval₂Hom_X'] at hh
    exact hh.trans (congrFun (hw k) t)
  exact v24_no_original_independent_extension_marks_can_be_generated_by_fewer_chart_coordinates_dec27
    H chartMap inputs z ind (by
      intro t
      change ev (chartMap t)=z t
      rcases t with ⟨k,i'⟩|⟨k,j'⟩
      · exact read k (.inl i')
      · exact read k (.inr j'))

#print axioms v24_no_original_independent_extension_marks_can_be_generated_by_fewer_chart_coordinates_dec27
#print axioms v24_original_all_independent_pairs_exclude_every_actual_matrix_of_rank_at_most_h_in_every_complex_extension_dec27
end
end RectangularH3.PaperPencil
