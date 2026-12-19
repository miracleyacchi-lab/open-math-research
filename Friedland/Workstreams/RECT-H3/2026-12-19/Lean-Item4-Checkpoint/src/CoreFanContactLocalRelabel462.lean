import CoreFanRawWordRelabel308
import CoreFanContactExtended308
import CoreFanLowChartBudget313

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r

theorem actual_local_contact_relabel462
    (e : I ⊕ J ≃ Fiber293 a b c) (π : Equiv.Perm (Fin r))
    (x : A ⊕ J → ℂ) (hx : eval x (fanRawPolyDen307 e) ≠ 0) (i : Fin r) :
    let x' := x ∘ fanRawWordPerm308 π
    (extendedBorder308 Sum.inl (fanRawWord307 e) i).map (eval x') =
      (extendedBorder308 Sum.inl (fanRawWord307 e) (π i)).map (eval x) ∧
    ((contactImagePoly300 (c:=c) i).map (eval (x' ∘ Sum.inl))) =
      ((contactImagePoly300 (c:=c) (π i)).map (eval (x ∘ Sum.inl))) := by
  dsimp only
  let x' := x ∘ fanRawWordPerm308 π
  have hf (q : Fiber293 a b c) : eval x' (fanRawWord307 e q)=eval x (fanRawWord307 e q) :=
    congrFun (fan_raw_word_relabel308 e π x hx) q
  have hmark (j : Fin r) (s : Fin a ⊕ Fin b ⊕ Fin c) :
      x' (Sum.inl (j,s))=x (Sum.inl (π j,s)) := rfl
  have hPair : (extendedPair308 (c:=c) Sum.inl i).map (eval x') =
      (extendedPair308 (c:=c) Sum.inl (π i)).map (eval x) := by
    rw [extendedPair_eval308,extendedPair_eval308]
    ext ⟨j,k⟩ s
    rcases s with s | s <;>
      simp only [Matrix.map_apply,pairPoly300,Matrix.of_apply] <;>
      split_ifs <;> simp [hmark]
  have hTest : (extendedTests308 Sum.inl (fanRawWord307 e) i).map (eval x') =
      (extendedTests308 Sum.inl (fanRawWord307 e) (π i)).map (eval x) := by
    simp only [extendedTests308,Matrix.map_mul,hPair]
    congr 1
    ext p q
    exact hf (q,p)
  have hHess : (extendedHessian308 Sum.inl (fanRawWord307 e) i).map (eval x') =
      (extendedHessian308 Sum.inl (fanRawWord307 e) (π i)).map (eval x) := by
    ext s l
    rcases s with s | s <;> rcases l with l | l <;>
      simp [extendedHessian308,Matrix.map_apply,hf,hmark]
  constructor
  · have ht' (p : Fin c) (q : PairArm300 a b) :
        eval x' (extendedTests308 Sum.inl (fanRawWord307 e) i p q)=
          eval x (extendedTests308 Sum.inl (fanRawWord307 e) (π i) p q) :=
      congrFun (congrFun hTest p) q
    have hh' (p q : PairArm300 a b) :
        eval x' (extendedHessian308 Sum.inl (fanRawWord307 e) i p q)=
          eval x (extendedHessian308 Sum.inl (fanRawWord307 e) (π i) p q) :=
      congrFun (congrFun hHess p) q
    ext s l
    rcases s with s | s <;> rcases l with l | l
    · exact ht' s l
    · simp [extendedBorder308,Matrix.map_apply]
    · exact hh' s l
    · simpa [extendedBorder308,Matrix.map_apply] using congrArg Neg.neg (ht' l s)
  · ext p (j|j)
    · have hp := congrFun (congrFun hPair p) j
      rw [extendedPair_eval308,extendedPair_eval308] at hPair
      exact congrFun (congrFun hPair p) j
    · simp [contactImagePoly300]

omit [Fintype J] in
theorem actual_radial_relabel462 (π : Equiv.Perm (Fin r)) (x : A ⊕ J → ℂ) :
    rawRadialSpan313 ((x ∘ fanRawWordPerm308 π) ∘ Sum.inl)=rawRadialSpan313 (x ∘ Sum.inl) := by
  have h i : literalRadial302 ((x ∘ fanRawWordPerm308 π) ∘ Sum.inl) i =
      literalRadial302 (x ∘ Sum.inl) (π i) := rfl
  unfold rawRadialSpan313
  congr 1
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨π i,(h i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨π.symm i,by rw [h,π.apply_symm_apply]⟩

#print axioms actual_local_contact_relabel462
#print axioms actual_radial_relabel462
end
end RectangularH3.FortyEight.SmallWide
