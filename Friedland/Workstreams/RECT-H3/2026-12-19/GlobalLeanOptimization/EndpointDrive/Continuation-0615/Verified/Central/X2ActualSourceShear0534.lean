import X2MixedNativeOrbit0338
namespace RectangularH3.X2
open Matrix LinearMap
open scoped BigOperators
variable {K B T J A D U E H V₁ V₂ V₃ N : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
local notation "F" => (B⊕T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃

/-- Literal raw realization of a change of the unused nonbasic columns.
Both inverse changes fix every basic-supported source vector, so the
W and shifted marked W' columns remain exactly the old ones. The true
source complement and target coefficients are transformed, not arbitrary
Y coordinates inserted outside the cofactor chart. -/
theorem x2_actual_source_shear0534
    (t : Slot→K) (star : Option T) (e : F≃A⊕(D⊕U)⊕E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (C Cinv : Matrix F F K) (hInv : C*Cinv=1)
    (hFix : ∀ v:F→K,(∀ q:T,v (.inr q)=0)→Cinv.mulVec v=v)
    (hS : (x2MixedOwnerSource0338 t star e).det≠0) :
    ∃ t' : Slot→K,
      (∀ l,t' (.slope l)=t (.slope l)) ∧
      (∀ l,t' (.speed l)=t (.speed l)) ∧
      (∀ l j,t' (.third l j)=t (.third l j)) ∧
      (∀ b a,t' (.w b a)=t (.w b a)) ∧
      (∀ a d,t' (.wp a d)=t (.wp a d)) ∧
      (∀ a c,t' (.wc a c)=t (.wc a c)) ∧ t' .anchor=t .anchor ∧
      (x2MixedOwnerSource0338 t' star e).det≠0 ∧
      cotypeMixedOwnerFrame2253 t' star e Next Out Own=
        cotypeMixedOwnerFrame2253 t star e Next Out Own * C := by
  classical
  let S := x2MixedOwnerSource0338 t star e
  let S' := Cinv*S
  have hCi : Cinv.det≠0 := by
    have hd := congrArg Matrix.det hInv
    rw [Matrix.det_mul,Matrix.det_one] at hd
    exact fun h=>by rw [h,mul_zero] at hd;exact zero_ne_one hd
  have hS' : S'.det≠0 := by
    change (Cinv*S).det≠0
    rw [Matrix.det_mul]
    exact mul_ne_zero hCi hS
  let c := S.det/S'.det
  let t' : Slot→K
    | .outRest l u => S' l (e.symm (.inr (.inl (.inr u))))
    | .rest l z => S' l (e.symm (.inr (.inr z)))
    | .nxtCoef l a => c*t (.nxtCoef l a)
    | .outCoef l a => c*t (.outCoef l a)
    | .ownCoef l a => c*t (.ownCoef l a)
    | s => t s
  have hs (l : F) (hl : ∀ q:T,S (.inr q) l=0) : S'.col l=S.col l :=
    hFix (S.col l) hl
  let L : Matrix F A K := cotypeBasicLift1444 (T:=T) (fun b a=>t (.w b a))
  let WP : Matrix A D K := fun a d=>t (.wp a d)
  let Dg : Matrix F F K := Matrix.diagonal (cotypeBasicCleared1419 (T:=T)
    (fun b=>t (.slope (.inl b))) (star.elim (t .anchor) (fun q=>t (.slope (.inr q)))))
  have hSame : x2MixedOwnerSource0338 t' star e=S' := by
    ext i l
    rcases he : e l with (a|((d|u)|z))
    · have hCol : S.col l=(cotypeBasicLift1444 (T:=T) (fun b a=>t (.w b a))).col a := by
        funext j
        change (cotypeFullOutSource1444 _ _ _ _ _) j (e l)=_
        rw [he]
        rfl
      have hSCol : S'.col l=S.col l := hs l (fun q=>congrFun hCol (.inr q))
      have hOld : (x2MixedOwnerSource0338 t' star e).col l=S.col l := by
        rw [hCol]
        funext j
        change (cotypeFullOutSource1444 _ _ _ _ _) j (e l)=_
        rw [he]
        rfl
      exact congrFun (hOld.trans hSCol.symm) i
    · have hCol : S.col l=(Dg*(L*WP)).col d := by
        funext j
        change (cotypeFullOutSource1444 _ _ _ _ _) j (e l)=_
        rw [he]
        rfl
      have hSCol : S'.col l=S.col l := hs l (fun q=>by
        rw [show S (.inr q) l=S.col l (.inr q) from rfl,hCol]
        change (Dg*(L*WP)) (.inr q) d=0
        dsimp only [Dg]
        rw [Matrix.diagonal_mul,Matrix.mul_apply]
        simp [L,cotypeBasicLift1444])
      have hOld : (x2MixedOwnerSource0338 t' star e).col l=S.col l := by
        rw [hCol]
        funext j
        change (cotypeFullOutSource1444 _ _ _ _ _) j (e l)=_
        rw [he]
        cases star <;> rfl
      exact congrFun (hOld.trans hSCol.symm) i
    · change (cotypeFullOutSource1444 _ _ _ _ _) i (e l)=_
      rw [he]
      change S' i (e.symm (.inr (.inl (.inr u))))=S' i l
      rw [←he,e.symm_apply_apply]
    · change (cotypeFullOutSource1444 _ _ _ _ _) i (e l)=_
      rw [he]
      change S' i (e.symm (.inr (.inr z)))=S' i l
      rw [←he,e.symm_apply_apply]
  let Target := (cotypeTarget1419 Next Out Own (fun v a=>t (.nxtCoef v a))
    (fun v a=>t (.outCoef v a)) (fun v a=>t (.ownCoef v a))).submatrix _root_.id e
  let Target' := (cotypeTarget1419 Next Out Own (fun v a=>t' (.nxtCoef v a))
    (fun v a=>t' (.outCoef v a)) (fun v a=>t' (.ownCoef v a))).submatrix _root_.id e
  have hT : Target'=c • Target := by
    ext i l
    rcases he : e l with (a|(a|a))
    · change (cotypeTarget1419 _ _ _ _ _ _) i (e l)=c*(cotypeTarget1419 _ _ _ _ _ _) i (e l)
      rw [he]
      change (∑ u:V₁,Next i u*(c*t (.nxtCoef u a)))=c*(∑ u:V₁,Next i u*t (.nxtCoef u a))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    · change (cotypeTarget1419 _ _ _ _ _ _) i (e l)=c*(cotypeTarget1419 _ _ _ _ _ _) i (e l)
      rw [he]
      change (∑ u:V₂,Out i u*(c*t (.outCoef u a)))=c*(∑ u:V₂,Out i u*t (.outCoef u a))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    · change (cotypeTarget1419 _ _ _ _ _ _) i (e l)=c*(cotypeTarget1419 _ _ _ _ _ _) i (e l)
      rw [he]
      change (∑ u:V₃,Own i u*(c*t (.ownCoef u a)))=c*(∑ u:V₃,Own i u*t (.ownCoef u a))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
  let Y := cotypeMixedOwnerFrame2253 t star e Next Out Own
  let Y' := cotypeMixedOwnerFrame2253 t' star e Next Out Own
  have hY : Y*S=S.det • Target := by
    change Target*S.adjugate*S=S.det • Target
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  have hY' : Y'*S'=S'.det • Target' := by
    have hYY : Y'=Target'*(x2MixedOwnerSource0338 t' star e).adjugate := rfl
    rw [hYY,hSame,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  have hEq : Y'*S'=(Y*C)*S' := by
    rw [hY',hT,smul_smul]
    have hd : S'.det*c=S.det := by dsimp [c]; field_simp
    rw [hd]
    change S.det • Target = (Y*C)*(Cinv*S)
    rw [Matrix.mul_assoc,←Matrix.mul_assoc C Cinv S,hInv,Matrix.one_mul,hY]
  have hRight := congrArg (fun Z : Matrix N F K=>Z*S'.adjugate) hEq
  simp only [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one] at hRight
  have hEnd : Y'=Y*C := by
    ext i l
    have h := congrFun (congrFun hRight i) l
    change S'.det*Y' i l=S'.det*(Y*C) i l at h
    exact mul_left_cancel₀ hS' h
  exact ⟨t',fun _=>rfl,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,
    rfl,hSame.symm ▸ hS',hEnd⟩
#print axioms x2_actual_source_shear0534
end RectangularH3.X2
