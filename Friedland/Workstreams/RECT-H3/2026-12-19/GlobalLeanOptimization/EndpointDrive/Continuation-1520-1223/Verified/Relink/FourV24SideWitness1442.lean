import FourV24SideMatrix1442
import FourV24SideMoment1442
import FourV24SideBase1442
import FourQuotientConormalConsume1405
import FourEpsilonReadback1405
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem side_contact_quotient1442 {b D m k l:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (Fin b) (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin b) ℂ) :
    Matrix.of (fun (row:(Fin 2⊕Fin D)×Fin m) (rx:Fin k×Fin l)=>
      (P.mulVec (sideContact1442 t Y w u row)) rx.1*ζ row.2 rx.2)=
      paperRawQuotientTests1405 t ζ Y w u P := by
  ext ⟨h|j,i⟩ ⟨r,x⟩
  · have hread : (P.mulVec (sideContact1442 t Y w u (.inl h,i))) r =
        ∑ v:Fin b,P r (h,v)*Y v i := by
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sideContact1442,mul_ite]
      rw [Fin.sum_univ_two]
      fin_cases h <;> simp
    simp only [Matrix.of_apply,paperRawQuotientTests1405,hread]
  · simp only [Matrix.of_apply,paperRawQuotientTests1405,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,Fin.sum_univ_two,sideContact1442,
      show (1:Fin 2)≠0 by decide,if_false,mul_zero,Finset.sum_const_zero,add_zero]
    simp_rw [side_marked_moment1442]
    simp only [if_true]

/-- Exact unprojected receiving-plane witness under the one actual
quotient rank. Each source moment acts on its own original third factor. -/
theorem side_witness1442 {b n l m D k:ℕ}
    (s:Fin n→ℂ) (y:Fin n→Fin b→ℂ) (hs:Function.Injective s)
    (hY:Function.Surjective (Matrix.of (fun v j=>y j v)).mulVec)
    (P:Matrix (Fin k) (Fin 2×Fin b) ℂ) (hP:Function.Surjective P.mulVec)
    (hKer:LinearMap.range (pairMatrix1302 s y).mulVecLin=LinearMap.ker P.mulVecLin)
    (t:Fin m→ℂ) (Y:Matrix (Fin b) (Fin m) ℂ) (ζ:Fin m→Fin l→ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ)
    (hRank:Function.Injective (paperRawQuotientTests1405 t ζ Y w u P).mulVec) :
    Function.Surjective (sideMatrix1442 s y
      (fun j=>Pi.single (Fin.castAdd l j) 1) t Y
      (fun j=>Fin.addCases (fun _=>0) (ζ j)) w u).mulVec := by
  classical
  let Z:Fin m→Fin (n+l)→ℂ:=fun j=>Fin.addCases (fun _=>0) (ζ j)
  let M:=sideMatrix1442 s y (fun j=>Pi.single (Fin.castAdd l j) 1) t Y Z w u
  apply (Contact.mulVec_injective_iff_transpose_surjective Mᵀ).mp
  intro p q hpq
  let U:=p-q
  have hU:Mᵀ.mulVec U=0 := by
    change Mᵀ.mulVecLin (p-q)=0
    rw [map_sub]
    exact sub_eq_zero.mpr hpq
  let F:Matrix (Fin (n+l)) (Fin 2×Fin b) ℂ:=fun i p=>U (i,p)
  have hBase (a:ArmIndex 2 b (n+l) n):
      (∑ p:Fin (n+l)×(Fin 2×Fin b), tangentMatrix (fun j h=>if h=0 then 1 else s j) y
      (fun j=>Pi.single (Fin.castAdd l j) 1) (p.2.1,p.2.2,p.1) a*F p.1 p.2)=0 :=
    congrFun hU (.inl a)
  obtain ⟨hLead,hPair⟩:=side_base_read1442 s y hs hY F hBase
  have hT (row:(Fin 2⊕Fin D)×Fin m):
      (∑ i:Fin (n+l),dotProduct (F i) (sideContact1442 t Y w u row)*Z row.2 i)=0 := by
    have hh:=congrFun hU (.inr row)
    change (∑ p:Fin (n+l)×(Fin 2×Fin b),sideContact1442 t Y w u row p.2*Z row.2 p.1*F p.1 p.2)=0 at hh
    rw [Fintype.sum_prod_type] at hh
    rw [show (∑ i:Fin (n+l),dotProduct (F i) (sideContact1442 t Y w u row)*Z row.2 i)=
      ∑ i:Fin (n+l), ∑ p:Fin 2×Fin b,sideContact1442 t Y w u row p*Z row.2 i*F i p from by
      simp only [dotProduct,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro p _;ring]
    exact hh
  have hRank' := hRank
  rw [←side_contact_quotient1442 t ζ Y w u P] at hRank'
  have hF:=two_plane_quotient_consume1405 P s y hP hKer F hLead hPair Z ζ
    (by intro i x; simp [Z]) (sideContact1442 t Y w u) hT hRank'
  apply sub_eq_zero.mp
  funext ⟨i,p⟩
  exact congrFun (congrFun hF i) p

#print axioms side_contact_quotient1442
#print axioms side_witness1442
end
end RectangularH3.Four.V24
