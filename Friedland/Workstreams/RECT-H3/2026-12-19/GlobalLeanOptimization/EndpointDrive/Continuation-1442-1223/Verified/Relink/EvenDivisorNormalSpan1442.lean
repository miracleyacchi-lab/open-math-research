import EvenDivisorPencilGeneric1442
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial
open RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

abbrev SpanRaw1442 (n B k:ℕ):=PCoords1302 B k ⊕ (Fin n×Fin B)
def spanRawP1442 {n B k:ℕ} (p:SpanRaw1442 n B k→ℂ) :
    Matrix (Fin k) (Fin 2×Fin B) ℂ := fun i j=>p (.inl (i,j))
def spanRawY1442 {n B k:ℕ} (p:SpanRaw1442 n B k→ℂ) (i:Fin n) :
    Fin B→ℂ := fun j=>p (.inr (i,j))

def normalSubsetPoly1442 {n B k:ℕ} (T:Finset (Fin n)) :
    Matrix (T×Fin 2) (Fin k) (MvPolynomial (SpanRaw1442 n B k) ℂ) :=
  fun r i =>∑ v:Fin B,X (.inl (i,(r.2,v)))*X (.inr (r.1.val,v))

theorem normalSubset_read1442 {n B k:ℕ} (T:Finset (Fin n))
    (p:SpanRaw1442 n B k→ℂ) (r:T×Fin 2) (i:Fin k) :
    ((normalSubsetPoly1442 T).map (eval p)) r i=
      (evenPencilBlock1442 (spanRawP1442 p) r.2*ᵥspanRawY1442 p r.1.val) i := by
  simp [normalSubsetPoly1442,evenPencilBlock1442,spanRawP1442,spanRawY1442,Matrix.map_apply,
    Matrix.mulVec,dotProduct]

/-- A literal normal-row span witness on any chosen subset of
ceil(k/2) points. The same raw quotient P and actual y-labels are
retained. At the shift pencil choose y_{j}=e_{2j+1}; its first and
second normal rows read coordinates 2j and 2j+1. -/
theorem generic_normal_subset_span1442 {n B k:ℕ} (hb:k<B)
    (T:Finset (Fin n)) (hT:T.card=(k+1)/2) :
    Contact.Generic (fun p:SpanRaw1442 n B k→ℂ=>∀ θ:Fin k→ℂ,
      (∀ i∈T,
        dotProduct θ (evenPencilBlock1442 (spanRawP1442 p) 0*ᵥspanRawY1442 p i)=0 ∧
        dotProduct θ (evenPencilBlock1442 (spanRawP1442 p) 1*ᵥspanRawY1442 p i)=0)→ θ=0) := by
  classical
  let e:T≃Fin ((k+1)/2):=Fintype.equivFinOfCardEq (by simpa using hT)
  let ycol (t:T):Fin B:=⟨2*(e t).val+1,by have: (e t).val<(k+1)/2:=(e t).isLt;omega⟩
  let p0:SpanRaw1442 n B k→ℂ:=fun r=>match r with
    | .inl (i,(h,v))=>physicalP0_1302 B k i (h,v)
    | .inr (t,v)=>if ht:t∈T then if v=ycol ⟨t,ht⟩ then 1 else 0 else 0
  let M:= (normalSubsetPoly1442 (B:=B) (k:=k) T).map (eval p0)
  have hEntry (t:T) (h:Fin 2) (i:Fin k) :
      M (t,h) i=
        if h=0 then (if (ycol t).val=i.val+1 then 1 else 0)
        else -(if (ycol t).val=i.val then 1 else 0) := by
    change ((normalSubsetPoly1442 (B:=B) (k:=k) T).map (eval p0)) (t,h) i=_
    rw [normalSubset_read1442]
    have hy : spanRawY1442 p0 t.val=Pi.single (ycol t) 1 := by
      funext j
      by_cases h:j=ycol t <;> simp [spanRawY1442,p0,t.property,h]
    rw [hy]
    -- read the literal selected second-factor column of the shift pencil
    change ((evenPencilBlock1442 (spanRawP1442 p0) h)*ᵥPi.single (ycol t) 1) i=_
    rw [Matrix.mulVec_single_one]
    rfl
  have hInj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro θ hθ
    have hh:=LinearMap.mem_ker.mp hθ
    funext i
    change θ i=0
    let u:Fin ((k+1)/2):=⟨i.val/2,by have:=i.isLt;omega⟩
    let t:T:=e.symm u
    have he : (ycol t).val=2*(i.val/2)+1 := by simp [ycol,t,u]
    by_cases hParity:i.val%2=0
    · have hcol:(ycol t).val=i.val+1 := by omega
      have hrow (j:Fin k) : M (t,0) j=if j=i then 1 else 0 := by
        rw [hEntry,if_pos rfl,hcol]
        by_cases hj:j=i
        · subst j;simp
        · have hn:i.val≠j.val:=fun h=>hj (Fin.ext h.symm)
          simp [hn,hj]
      have hz:=congrFun hh (t,0)
      change (∑ j,M (t,0) j*θ j)=0 at hz
      simpa only [hrow,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hz
    · have hcol:(ycol t).val=i.val := by have:=Nat.mod_lt i.val (by decide:0<2);omega
      have hrow (j:Fin k) : M (t,1) j=if j=i then -1 else 0 := by
        rw [hEntry,if_neg (by decide:(1:Fin 2)≠0),hcol]
        by_cases hj:j=i
        · subst j;simp
        · have hn:i.val≠j.val:=fun h=>hj (Fin.ext h.symm)
          simp [hn,hj]
      have hz:=congrFun hh (t,1)
      change (∑ j,M (t,1) j*θ j)=0 at hz
      simpa [hrow,ite_mul] using hz
  apply (Contact.generic_injective (normalSubsetPoly1442 T) ⟨p0,hInj⟩).mono
  intro p h θ ht
  apply h
  funext r
  rcases r with ⟨u,d⟩
  change (∑ i,((normalSubsetPoly1442 T).map (eval p)) (u,d) i*θ i)=
      (∑ i,((normalSubsetPoly1442 T).map (eval p)) (u,d) i*(0:Fin k→ℂ) i)
  simp only [normalSubset_read1442,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  have hEq:=ht u.val u.property
  change dotProduct (evenPencilBlock1442 (spanRawP1442 p) d*ᵥspanRawY1442 p u.val) θ=0
  rw [dotProduct_comm]
  fin_cases d
  · exact hEq.1
  · exact hEq.2

theorem generic_all_normal_spans1442 {n B k:ℕ} (hb:k<B) :
    Contact.Generic (fun p:SpanRaw1442 n B k→ℂ=>∀ T:Finset (Fin n), T.card=(k+1)/2→
      ∀ θ:Fin k→ℂ,(∀ i∈T,
        dotProduct θ (evenPencilBlock1442 (spanRawP1442 p) 0*ᵥspanRawY1442 p i)=0 ∧
        dotProduct θ (evenPencilBlock1442 (spanRawP1442 p) 1*ᵥspanRawY1442 p i)=0)→θ=0) := by
  classical
  let S:={T:Finset (Fin n)//T.card=(k+1)/2}
  have hg (T:S):=generic_normal_subset_span1442 (n:=n) (B:=B) (k:=k) hb T.val T.property
  exact (generic_forall hg).mono (fun p h T hT=>h ⟨T,hT⟩)
#print axioms generic_all_normal_spans1442
end
end RectangularH3.EvenDivisor
