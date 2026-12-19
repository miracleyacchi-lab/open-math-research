import CoreFanRawWordRelabel308
import CoreFanContactExtended308

/-! One literal kernel includes selected bordered velocities and the
coefficients of all the actual marked radials. Relabelings fixing the
selected labels act only on the radial columns. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix
noncomputable section
variable {a b c r : ℕ} {σ T : Type*} [DecidableEq T]
abbrev FanRelRows372 (T : Type*) (a b c : ℕ) := (T × Row302 a b c) ⊕ (Fin a × Fin b)
abbrev FanRelCols372 (T : Type*) (a b c r : ℕ) := (T × Col302 a b c) ⊕ Fin r

def fanWeightedActualRel372 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (t : T → Fin r) :
    Matrix (FanRelRows372 T a b c) (FanRelCols372 T a b c r) (MvPolynomial σ ℂ) :=
  Matrix.of fun p q => match p,q with
  | .inl (i,k), .inl (j,l) => if i=j then extendedBorder308 e f (t i) k l else 0
  | .inl _, .inr _ => 0
  | .inr u, .inl (j,l) => rename e (contactImagePoly300 (c:=c) (t j) u l)
  | .inr u, .inr j => X (e (j,.inl u.1)) * X (e (j,.inr (.inl u.2)))

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r

theorem fan_weighted_actual_rel_relabel372
    (e : I ⊕ J ≃ Fiber293 a b c) (t : T → Fin r)
    (π : Equiv.Perm (Fin r)) (ht : ∀ i, π (t i)=t i)
    (x : A ⊕ J → ℂ) (hx : eval x (fanRawPolyDen307 e) ≠ 0) :
    (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t).map (eval (x ∘ fanRawWordPerm308 π)) =
      ((fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t).map (eval x)).submatrix _root_.id
        (Equiv.sumCongr (Equiv.refl _) π) := by
  let x' := x ∘ fanRawWordPerm308 π
  have hf (q : Fiber293 a b c) : eval x' (fanRawWord307 e q)=eval x (fanRawWord307 e q) :=
    congrFun (fan_raw_word_relabel308 e π x hx) q
  have hmark (i : Fin r) (s : Fin a ⊕ Fin b ⊕ Fin c) :
      x' (Sum.inl (i,s))=x (Sum.inl (π i,s)) := rfl
  have hPair (i : T) :
      (extendedPair308 (c:=c) Sum.inl (t i)).map (eval x') =
      (extendedPair308 (c:=c) Sum.inl (t i)).map (eval x) := by
    rw [extendedPair_eval308,extendedPair_eval308]
    ext ⟨j,k⟩ s
    rcases s with s | s <;>
      simp only [Matrix.map_apply,pairPoly300,Matrix.of_apply] <;>
      split_ifs <;> simp [hmark,ht]
  have hTest (i : T) :
      (extendedTests308 Sum.inl (fanRawWord307 e) (t i)).map (eval x') =
      (extendedTests308 Sum.inl (fanRawWord307 e) (t i)).map (eval x) := by
    rw [extendedTests308,Matrix.map_mul,Matrix.map_mul,hPair]
    congr 1
    ext p q
    exact hf (q,p)
  have hHess (i : T) :
      (extendedHessian308 Sum.inl (fanRawWord307 e) (t i)).map (eval x') =
      (extendedHessian308 Sum.inl (fanRawWord307 e) (t i)).map (eval x) := by
    ext s l
    rcases s with s | s <;> rcases l with l | l <;>
      simp [extendedHessian308,Matrix.map_apply,hf,hmark,ht]
  have hBor (i : T) :
      (extendedBorder308 Sum.inl (fanRawWord307 e) (t i)).map (eval x') =
      (extendedBorder308 Sum.inl (fanRawWord307 e) (t i)).map (eval x) := by
    have ht' (p : Fin c) (q : PairArm300 a b) :
        eval x' (extendedTests308 Sum.inl (fanRawWord307 e) (t i) p q)=
          eval x (extendedTests308 Sum.inl (fanRawWord307 e) (t i) p q) :=
      congrFun (congrFun (hTest i) p) q
    have hh' (p q : PairArm300 a b) :
        eval x' (extendedHessian308 Sum.inl (fanRawWord307 e) (t i) p q)=
          eval x (extendedHessian308 Sum.inl (fanRawWord307 e) (t i) p q) :=
      congrFun (congrFun (hHess i) p) q
    ext s l
    rcases s with s | s <;> rcases l with l | l
    · exact ht' s l
    · simp [extendedBorder308,Matrix.map_apply]
    · exact hh' s l
    · simpa [extendedBorder308,Matrix.map_apply] using congrArg Neg.neg (ht' l s)
  ext p q
  change eval x' (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t p q) =
    eval x (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t p
      (Equiv.sumCongr (Equiv.refl _) π q))
  rcases p with ⟨i,k⟩ | ⟨u,v⟩ <;> rcases q with ⟨j,l⟩ | j
  · by_cases hij : i=j
    · simpa [fanWeightedActualRel372,hij] using congrFun (congrFun (hBor i) k) l
    · simp [fanWeightedActualRel372,hij]
  · simp [fanWeightedActualRel372]
  · rcases l with l | l
    · exact congrFun (congrFun (hPair j) (u,v)) l
    · simp [fanWeightedActualRel372,contactImagePoly300]
  · simp [fanWeightedActualRel372,hmark]

#print axioms fan_weighted_actual_rel_relabel372
end
end RectangularH3.FortyEight.SmallWide
