import X2ActualPrimaryExtraDeform0534
import X2ExactPureResidualCarry1521
import ContactOpen
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.X2
open Matrix MvPolynomial Module Submodule LinearMap RectangularH3.Contact RectangularH3.X1
open scoped BigOperators
variable {K G N I J L : Type*} [Field K] [Infinite K]
  [Fintype G] [Fintype N] [Fintype I] [Fintype J] [Fintype L]
variable {B E : G→Type*} [∀u,Fintype (B u)] [∀u,Fintype (E u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (E u)]

private theorem range_sum_elim0615 {U V Z : Type*} (f : U→Z) (g : V→Z) :
    Set.range (Sum.elim f g) = Set.range f ∪ Set.range g := by
  ext x
  constructor
  · rintro ⟨l,rfl⟩
    cases l with
    | inl l => exact Or.inl ⟨l,rfl⟩
    | inr l => exact Or.inr ⟨l,rfl⟩
  · rintro (⟨l,rfl⟩|⟨l,rfl⟩)
    · exact ⟨Sum.inl l,rfl⟩
    · exact ⟨Sum.inr l,rfl⟩

/-- Fill the exact residual quotient by original unused nonbasic labels.
All owners use ONE parameter. The frozen basic/core columns can therefore
be retained even when a requested complete extra-column frame at 1 would
be singular. The determinant guards come from 0, not from that rank witness. -/
theorem x2_actual_residual_deform0615
    (Y : ∀u,Matrix N (B u⊕E u) K)
    (P : (N→K)→ₗ[K](I→K))
    (fixed : L→I×J→K)
    (free : Finset (Σu,E u))
    (hFree : finrank K ((I×J→K) ⧸ span K (Set.range fixed)) ≤ free.card)
    (hOnto : ∀ l∈free,Function.Surjective (P.comp (Y l.1).mulVecLin)) :
    ∃ s : Finset (Σu,E u),s⊆free ∧
      ∃ z : s→J→K,∃ Cmat : ∀u,Matrix (B u⊕E u) (B u⊕E u) K,
      (∀u,(Cmat u).det≠0) ∧
      (∀u x,(∀ q:E u,x (.inr q)=0)→(Cmat u).mulVec x=x) ∧
      (∀u q,(⟨u,q⟩ : Σu,E u)∉s→(Y u*Cmat u).col (.inr q)=(Y u).col (.inr q)) ∧
      span K (Set.range fixed) ⊔
        span K (Set.range (fun l:s=>freeThirdColumn0134
          (P ((Y l.val.1*Cmat l.val.1).col (.inr l.val.2))) (z l)))=⊤ := by
  classical
  obtain ⟨s,hs,_,y,z,_,hSpan⟩ :=
    exact_pure_residual_carry1521 (span K (Set.range fixed)) free hFree
  let keep (u:G) := (Finset.univ : Finset (E u)).filter (fun q=>(⟨u,q⟩ : Σu,E u)∉s)
  let want (u:G) (q:E u) : I→K :=
    if h : (⟨u,q⟩ : Σu,E u)∈s then y ⟨⟨u,q⟩,h⟩ else P ((Y u).col (.inr q))
  have hLoc (u:G) : ∃ D : Matrix (B u⊕E u) (B u⊕E u) (MvPolynomial Unit K),
      eval (0 : Unit→K) D.det≠0 ∧
      (∀ t : Unit→K,∀ x,(∀ q:E u,x (.inr q)=0)→(D.map (eval t)).mulVec x=x) ∧
      (∀ t : Unit→K,∀ q, (⟨u,q⟩ : Σu,E u)∉s→(Y u*(D.map (eval t))).col (.inr q)=(Y u).col (.inr q)) ∧
      (∀ q,P ((Y u*(D.map (eval (1 : Unit→K)))).col (.inr q))=want u q) := by
    by_cases h : ∃q:E u,(⟨u,q⟩ : Σu,E u)∈s
    · obtain ⟨q,hq⟩ := h
      obtain ⟨D,hD,hBasic,hKeep,hY⟩ := x2_actual_primary_extra_deform0534 (Y u) P
        (hOnto _ (hs hq)) (keep u) (want u) (fun q hq=>dif_neg (Finset.mem_filter.mp hq).2)
      exact ⟨D,hD,hBasic,fun t q hq=>hKeep t q (Finset.mem_filter.mpr ⟨Finset.mem_univ q,hq⟩),hY⟩
    · refine ⟨1,?_,?_,?_,?_⟩
      · rw [Matrix.det_one,map_one];exact one_ne_zero
      · intro t x _
        rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]
      · intro t q _
        rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
      · intro q
        rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
        simp only [want,dif_neg (fun hq=>h ⟨q,hq⟩)]
  choose D hD hBasic hKeep hY using hLoc
  let proj (u:G) := P.toMatrix' * Y u
  let Ypol (u:G) := (proj u).map (C : K→+* MvPolynomial Unit K) * D u
  have hYP (t:Unit→K) (u:G) : (Ypol u).map (eval t)=P.toMatrix'*(Y u*(D u).map (eval t)) := by
    have hMap : ((proj u).map (C : K→+* MvPolynomial Unit K)).map (eval t)=proj u := by
      ext i j
      simp [Matrix.map_apply]
    rw [show Ypol u=(proj u).map (C : K→+* MvPolynomial Unit K)*D u from rfl,
      Matrix.map_mul,hMap]
    change (P.toMatrix' * Y u)*(D u).map (eval t)=P.toMatrix'*(Y u*(D u).map (eval t))
    rw [Matrix.mul_assoc]
  have hCol (t:Unit→K) (u:G) (q:E u) :
      ((Ypol u).map (eval t)).col (.inr q)=P ((Y u*(D u).map (eval t)).col (.inr q)) := by
    rw [hYP]
    change P.toMatrix'.mulVec ((Y u*(D u).map (eval t)).col (.inr q))=_
    exact LinearMap.toMatrix'_mulVec P _
  let A : Matrix (I×J) (L⊕s) (MvPolynomial Unit K) := fun r l=>
    Sum.elim (fun k=>C (fixed k r))
      (fun k=>(Ypol k.val.1) r.1 (.inr k.val.2)*C (z k r.2)) l
  have hCols (t : Unit→K) :
      span K (Set.range (A.map (eval t)).col) =
        span K (Set.range fixed) ⊔ span K (Set.range (fun l:s=>
          freeThirdColumn0134 (P ((Y l.val.1*(D l.val.1).map (eval t)).col (.inr l.val.2))) (z l))) := by
    have he (l : L⊕s) : (A.map (eval t)).col l = Sum.elim fixed
        (fun l:s=>freeThirdColumn0134 (P ((Y l.val.1*(D l.val.1).map (eval t)).col (.inr l.val.2))) (z l)) l := by
      cases l with
      | inl l =>
        funext r
        exact eval_C _
      | inr l =>
        funext r
        change eval t ((Ypol l.val.1) r.1 (.inr l.val.2)*C (z l r.2)) = _
        rw [map_mul,eval_C]
        change (((Ypol l.val.1).map (eval t)).col (.inr l.val.2)) r.1*z l r.2 = _
        rw [hCol]
        rfl
    rw [show (A.map (eval t)).col = _ from funext he,range_sum_elim0615,Submodule.span_union]
  have hOne : span K (Set.range (A.map (eval (1 : Unit→K))).col)=⊤ := by
    rw [hCols]
    have hE : (fun l:s=>freeThirdColumn0134 (P ((Y l.val.1*(D l.val.1).map (eval (1 : Unit→K))).col (.inr l.val.2))) (z l)) =
      fun l:s=>freeThirdColumn0134 (y l) (z l) := by
      funext l
      rw [hY]
      simp only [want,dif_pos l.property]
    rw [hE]
    exact hSpan
  have hSurj : Function.Surjective (A.map (eval (1 : Unit→K))).mulVec := by
    change Function.Surjective ⇑(A.map (eval (1 : Unit→K))).mulVecLin
    apply LinearMap.range_eq_top.mp
    rwa [Matrix.range_mulVecLin]
  have hG := generic_surjective A ⟨1,hSurj⟩
  have hInv : Generic (fun t : Unit→K=>∀u,eval t (D u).det≠0) :=
    generic_forall (fun u=>⟨(D u).det,fun h=>hD u (by rw [h,map_zero]),fun _ h=>h⟩)
  obtain ⟨t,ht,hdet⟩ := (hG.and hInv).nonempty
  refine ⟨s,hs,z,fun u=>(D u).map (eval t),?_,fun u=>hBasic u t,fun u=>hKeep u t,?_⟩
  · intro u
    change ((D u).map (eval t)).det≠0
    have h := hdet u
    rw [(eval t).map_det] at h
    exact h
  · have hT : span K (Set.range (A.map (eval t)).col)=⊤ := by
      rw [←Matrix.range_mulVecLin]
      exact LinearMap.range_eq_top.mpr (show Function.Surjective ⇑(A.map (eval t)).mulVecLin from ht)
    rw [hCols] at hT
    exact hT

#print axioms x2_actual_residual_deform0615
end RectangularH3.X2
