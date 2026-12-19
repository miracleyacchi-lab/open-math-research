import CoreFanLiteralDominance331
import SmallWideCoreIndexGraph156

/-! The private row bases can be restored without changing the scalar
coordinates. Every nonzero full-record polynomial has a nonzero
restriction in the normalized graph chart for one fixed invertible
private change of basis per selected row. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped BigOperators
noncomputable section
variable {H I O S K : Type}
variable [Fintype H] [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

abbrev FanPrivate344 (H O I : Type) := H → Matrix O I ℂ

def fanPrivateProject344 (F : FanPrivate344 H O I) (L : H → Matrix I O ℂ) :
    FanPrivate344 H O I →ₗ[ℂ] FanPrivate344 H O I where
  toFun A i := (1-F i*L i) * A i
  map_add' A B := by funext i; exact Matrix.mul_add _ _ _
  map_smul' c A := by
    funext i
    change (1-F i*L i) * (c • A i) = c • ((1-F i*L i) * A i)
    exact Matrix.mul_smul _ _ _

omit [DecidableEq O] in
theorem fan_private_regular344 (F : FanPrivate344 H O I) (L : H → Matrix I O ℂ)
    (hL : ∀ i, L i * F i = 1) :
    Generic (fun x : (S ⊕ (H × O × I) → ℂ) =>
      ∀ i, (L i * Matrix.of (fun d j => x (.inr (i,d,j)))).det ≠ 0) := by
  classical
  apply generic_forall
  intro i
  let A : Matrix O I (MvPolynomial (S ⊕ (H × O × I)) ℂ) :=
    Matrix.of fun d j => X (.inr (i,d,j))
  let P := (L i).map C * A
  have he (x : S ⊕ (H × O × I) → ℂ) :
      eval x P.det = (L i * Matrix.of (fun d j => x (.inr (i,d,j)))).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show P = _ from rfl, Matrix.map_mul]
    congr 2
    · ext d j
      simp
    · ext d j
      simp [A]
  have hs : eval (Sum.elim (fun _ => 0) (fun b : H × O × I => F b.1 b.2.1 b.2.2))
      P.det = 1 := by
    rw [he]
    change (L i * F i).det = 1
    rw [hL i, Matrix.det_one]
  exact ⟨P.det,fun h => one_ne_zero (by rw [← hs,h,map_zero]),fun x hx => by rwa [he x] at hx⟩

omit [Fintype H] in
theorem fan_private_normalize344 (F A : FanPrivate344 H O I) (L : H → Matrix I O ℂ)
    (hL : ∀ i, L i * F i = 1) (hA : ∀ i, (L i * A i).det ≠ 0) :
    ∃ B : H → Matrix I I ℂ, (∀ i, (B i).det ≠ 0) ∧
      ∃ z : LinearMap.range (fanPrivateProject344 F L),
        ∀ i, (F i + z.val i)*B i = A i := by
  classical
  choose U hU hUA hOrth hGraph using fun i => core_graph_model156 (F i) (A i) (L i) (hL i) (hA i)
  refine ⟨fun i => L i*A i,hA,⟨fanPrivateProject344 F L U,⟨U,rfl⟩⟩,?_⟩
  intro i
  change (F i + (1-F i*L i)*U i)*(L i*A i) = A i
  have hu : F i + (1-F i*L i)*U i = U i := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hU i,Matrix.mul_one]
    abel
  rw [hu]
  exact hUA i

theorem fan_private_guard_pullback344 [Fintype K] (F : FanPrivate344 H O I) (L : H → Matrix I O ℂ)
    (hL : ∀ i, L i * F i = 1)
    (J : LinearMap.range (fanPrivateProject344 F L) ≃ₗ[ℂ] (K → ℂ))
    (P : MvPolynomial (S ⊕ (H × O × I)) ℂ) (hP : P ≠ 0) :
    ∃ B : H → Matrix I I ℂ, (∀ i, (B i).det ≠ 0) ∧
      ∃ Q : MvPolynomial (S ⊕ K) ℂ, Q ≠ 0 ∧ ∀ (s : S → ℂ) (z : K → ℂ),
        eval (Sum.elim s z) Q = eval (Sum.elim s (fun b : H × O × I =>
          ((F b.1 + (J.symm z).val b.1)*B b.1) b.2.1 b.2.2)) P := by
  classical
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨x,hx,hA⟩ := (show Generic (fun x => eval x P ≠ 0) from ⟨P,hP,fun _ h => h⟩).and
    (fan_private_regular344 (S:=S) F L hL) |>.nonempty
  obtain ⟨B,hB,Z,hZ⟩ := fan_private_normalize344 F
    (fun i => Matrix.of (fun d j => x (.inr (i,d,j)))) L hL hA
  let V : (H × O × I) → (K → ℂ) →ₗ[ℂ] ℂ := fun b =>
    { toFun := fun z => ((J.symm z).val b.1 * B b.1) b.2.1 b.2.2
      map_add' := by intro z w; simp [Matrix.add_mul]
      map_smul' := by intro c z; simp [Matrix.smul_mul,smul_eq_mul] }
  let f : S ⊕ (H × O × I) → MvPolynomial (S ⊕ K) ℂ :=
    Sum.elim (fun s => X (.inl s)) (fun b =>
      C ((F b.1*B b.1) b.2.1 b.2.2) +
        ∑ k, C (V b (Pi.single k 1)) * X (.inr k))
  have he (s : S → ℂ) (z : K → ℂ) :
      eval (Sum.elim s z) (bind₁ f P) = eval (Sum.elim s (fun b : H × O × I =>
        ((F b.1 + (J.symm z).val b.1)*B b.1) b.2.1 b.2.2)) P := by
    change aeval (Sum.elim s z) (bind₁ f P) = aeval _ P
    rw [aeval_bind₁]
    apply congrArg (fun u => aeval u P)
    funext j
    rcases j with j | b
    · simp [f]
    · have hz : (∑ k, z k • (Pi.single k 1 : K → ℂ)) = z := by
        funext k
        simp [Finset.sum_apply,Pi.single_apply]
      have hv : (∑ k, V b (Pi.single k 1) * z k) = V b z := by
        conv_rhs => rw [← hz]
        simp [map_smul,smul_eq_mul,mul_comm]
      change eval (Sum.elim s z) (f (.inr b)) = _
      simp only [f, Sum.elim_inr, map_add,map_sum,map_mul,eval_C,eval_X]
      rw [hv,Matrix.add_mul]
      rfl
  refine ⟨B,hB,bind₁ f P,?_,he⟩
  intro hzero
  have hh := he (x ∘ Sum.inl) (J Z)
  rw [hzero,map_zero,LinearEquiv.symm_apply_apply] at hh
  have hArg : Sum.elim (x ∘ Sum.inl) (fun b : H × O × I =>
      ((F b.1 + Z.val b.1)*B b.1) b.2.1 b.2.2) = x := by
    funext i
    rcases i with i | ⟨i,d,j⟩
    · rfl
    · exact congrFun (congrFun (hZ i) d) j
  rw [hArg] at hh
  exact hx hh.symm

#print axioms fan_private_guard_pullback344
end
end RectangularH3.FortyEight.SmallWide
