import Actual683
namespace RectangularH3.PaperPencil
open MvPolynomial
noncomputable section
/-- Polynomial parametrization of a single hyperplane, written over ANY ring.
The pivot is multiplied into all unconstrained coordinates, rather than putting
an inverse into the chart. At an actual point only the recovery of its parameters
uses division by the designated known nonzero pivot. -/
def paperPivotMarkP60 {K I : Type} [CommRing K] [Fintype I] [DecidableEq I]
    (p : I) (c : I→K) (v : {i : I // i≠p}→K) (i : I) : K :=
  if h : i=p then -(∑j : I,if hj : j=p then 0 else c j*v ⟨j,hj⟩) else c p*v ⟨i,h⟩
theorem paper_pivot_mark_natural_p60 {K S I : Type} [CommRing K] [CommRing S] [Fintype I] [DecidableEq I]
    (f : K→+*S) (p : I) (c : I→K) (v : {i : I // i≠p}→K) (i : I) :
    f (paperPivotMarkP60 p c v i)=paperPivotMarkP60 p (fun j=>f (c j)) (fun j=>f (v j)) i := by
  classical
  by_cases h : i=p
  · subst i;rw [paperPivotMarkP60,dif_pos rfl,paperPivotMarkP60,dif_pos rfl,map_neg,map_sum]
    congr 1;apply Finset.sum_congr rfl;intro j _
    by_cases hj : j=p <;> simp [hj]
  · rw [paperPivotMarkP60,dif_neg h,paperPivotMarkP60,dif_neg h,map_mul]
theorem paper_pivot_mark_represent_p60 {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (p : I) (c x : I→K) (hp : c p≠0) (hx : (∑i,c i*x i)=0) :
    ∃v : {i : I // i≠p}→K,paperPivotMarkP60 p c v=x := by
  classical
  let U:={i : I // i≠p};let v : U→K:=fun i=>x i.val/c p
  let u (j : I):=if j=p then 0 else c j*x j
  have hs : (∑j,u j)+c p*x p=0 := by
    let w (j : I):=if j=p then c p*x p else 0
    have hw : (∑j,w j)=c p*x p:=by simp [w]
    rw [←hw,←Finset.sum_add_distrib,←hx]
    apply Finset.sum_congr rfl;intro j _
    by_cases hj : j=p <;> simp [u,w,hj]
  refine ⟨v,funext fun i=>?_⟩
  by_cases h : i=p
  · subst i;rw [paperPivotMarkP60,dif_pos rfl]
    have eq : (∑j : I,if hj : j=p then 0 else c j*v ⟨j,hj⟩)=(∑j,u j)/c p := by
      rw [div_eq_mul_inv,Finset.sum_mul];apply Finset.sum_congr rfl;intro j _
      by_cases hj : j=p <;> simp [hj,u,v,div_eq_mul_inv,mul_assoc]
    rw [eq,←neg_div]
    apply (div_eq_iff hp).mpr
    calc -(∑j,u j)=c p*x p := by rw [←eq_neg_of_add_eq_zero_right hs]
         _=x p*c p:=mul_comm _ _
  · rw [paperPivotMarkP60,dif_neg h]
    dsimp [v];field_simp [hp]
end
end RectangularH3.PaperPencil
namespace RectangularH3.PaperPencil
open MvPolynomial
noncomputable section
def paperPointFreeP60 {A B : Type} : A⊕B→Type
  | .inl p=>{i : A // i≠p}⊕B
  | .inr p=>A⊕{i : B // i≠p}
instance {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (k : A⊕B) :
    Fintype (paperPointFreeP60 k) := by cases k <;> dsimp only [paperPointFreeP60] <;> infer_instance
/-- Two genuine affine charts for each actual point: solve an x-coordinate using a fixed
nonzero matrix entry if the whole row of contractions vanishes; otherwise solve one
y-coordinate using that row. Every represented coordinate is polynomial. -/
def paperPivotPairP60 {K A B : Type} [CommRing K] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (D : A→B→K) (col : B) : (s : A⊕B)→(paperPointFreeP60 s→K)→(A⊕B→K)
  | .inl p,v=>Sum.elim (paperPivotMarkP60 p (fun i=>D i col) (fun i=>v (.inl i))) (fun j=>v (.inr j))
  | .inr q,v=>Sum.elim (fun i=>v (.inl i))
    (paperPivotMarkP60 q (fun j=>∑i,D i j*v (.inl i)) (fun j=>v (.inr j)))
theorem paper_pivot_pair_natural_p60 {K S A B : Type} [CommRing K] [CommRing S]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : K→+*S) (D : A→B→K)
    (col : B) (s : A⊕B) (v : paperPointFreeP60 s→K) (i : A⊕B) :
    f (paperPivotPairP60 D col s v i)=paperPivotPairP60 (fun i j=>f (D i j)) col s (fun j=>f (v j)) i := by
  cases s with
  | inl p =>
    cases i with
    | inl j =>
      simp only [paperPivotPairP60,Sum.elim_inl]
      exact paper_pivot_mark_natural_p60 f p (fun i=>D i col) (fun i=>v (.inl i)) j
    | inr j => rfl
  | inr q =>
    cases i with
    | inl j => rfl
    | inr j =>
      simp only [paperPivotPairP60,Sum.elim_inr]
      have h:=paper_pivot_mark_natural_p60 f q (fun j=>∑i,D i j*v (.inl i)) (fun i=>v (.inr i)) j
      simpa only [map_sum,map_mul] using h
theorem paper_actual_zero_pair_chart_p60 {K A B : Type} [Field K] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (D : A→B→K) (i₀ : A) (j₀ : B) (hD : D i₀ j₀≠0)
    (x : A→K) (y : B→K) (hz : (∑j,(∑i,D i j*x i)*y j)=0) :
    ∃(s : A⊕B) (v : paperPointFreeP60 s→K),paperPivotPairP60 D j₀ s v=Sum.elim x y := by
  classical
  let c (j : B):=∑i,D i j*x i
  by_cases hit : ∃j,c j≠0
  · obtain ⟨q,hq⟩:=hit
    obtain ⟨w,hw⟩:=paper_pivot_mark_represent_p60 q c y hq hz
    refine ⟨.inr q,Sum.elim x w,funext ?_⟩;rintro (i|j)
    · rfl
    · exact congrFun hw j
  · have hz' : (∑i,D i j₀*x i)=0:=by by_contra h;exact hit ⟨j₀,h⟩
    obtain ⟨w,hw⟩:=paper_pivot_mark_represent_p60 i₀ (fun i=>D i j₀) x hD hz'
    refine ⟨.inl i₀,Sum.elim w y,funext ?_⟩;rintro (i|j)
    · exact congrFun hw i
    · rfl
end
end RectangularH3.PaperPencil
