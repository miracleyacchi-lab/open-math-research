import ProjectiveRawSupport
/-! The chart's infinitesimal owner directions integrate to actual moving
product columns simultaneously. The quadratic term is essential when
both factors move. -/
namespace RectangularH3.Projective
open Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L C I V X Y R : Type*} [Field K] [Fintype H] [Fintype L] [Fintype C]
  [Fintype V] [DecidableEq H] [DecidableEq L] [DecidableEq C]
  {O D : C → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [∀ j, Fintype (O j)]

def productColumns (sel : R ↪ X×Y) (B : Matrix (X×Y) (X×Y) K) : Prop :=
  ∀ o : R, ∃ x : X → K, ∃ y : Y → K, B.col (sel o) = product x y

theorem sum_product_velocity
    (W : V → Matrix (X×Y) (X×Y) K) (z : V → K)
    (s : X×Y) (x : X → K) (y : Y → K)
    (h : ∀ i, ∃ u v, (W i).col s = productVelocity x u y v) :
    ∃ u v, (∑ i,z i • W i).col s = productVelocity x u y v := by
  choose u v hv using h
  refine ⟨fun a => ∑ i,z i*u i a,fun b => ∑ i,z i*v i b,?_⟩
  funext t
  have he (i : V) : W i t s = u i t.1 * y t.2 + x t.1 * v i t.2 := congrFun (hv i) t
  simp only [Matrix.col_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,he,
    productVelocity,Pi.add_apply,product,Finset.sum_mul,Finset.mul_sum,mul_add,
    Finset.sum_add_distrib,mul_assoc,mul_left_comm (x t.1)]

theorem lift_product_velocity (sel : R ↪ X×Y) (B V₁ : Matrix (X×Y) (X×Y) K)
    (h : ∀ o, ∃ x y u v, B.col (sel o) = product x y ∧
      V₁.col (sel o) = productVelocity x u y v) :
    ∃ P : Matrix (X×Y) (X×Y) K[X], pCoeff 0 P = B ∧ pCoeff 1 P = V₁ ∧
      ∀ t, productColumns sel (P.map (evalRingHom t)) := by
  classical
  choose x y u v hb hv using h
  let g (o : R) := product (u o) (v o)
  let T := Function.extend sel g 0
  let P : Matrix (X×Y) (X×Y) K[X] := of fun i j =>
    Polynomial.C (B i j) + (Polynomial.C (V₁ i j) + Polynomial.C (T j i)*Polynomial.X)*Polynomial.X
  refine ⟨P,?_,?_,?_⟩
  · ext i j
    simp [pCoeff,P,coeff_zero_eq_eval_zero]
  · ext i j
    simp [pCoeff,P,coeff_mul_X]
  intro t o
  refine ⟨fun a => x o a + t*u o a,fun b => y o b + t*v o b,?_⟩
  funext i
  have h0 : B i (sel o) = x o i.1 * y o i.2 := congrFun (hb o) i
  have h1 : V₁ i (sel o) = u o i.1 * y o i.2 + x o i.1 * v o i.2 := congrFun (hv o) i
  have h2 : T (sel o) i = u o i.1 * v o i.2 := congrFun (sel.injective.extend_apply g 0 o) i
  simp [P,h0,h1,h2,product]
  ring

variable (es : H ↪ C) (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (p : ChartInputs H L C K D)

def ownerFirst (o : Outputs O) := (p.1 o.1).col (eb o.1 (.inl o.2))
def ownerSecond (K : Type*) [Field K] (o : Outputs O) : C → K := Pi.single o.1 1

theorem raw_base_owner (o : Outputs O) :
    (rawChart es eb p).basis.col (ownerSel eb o) =
      product (ownerFirst eb p o) (ownerSecond K o) := by
  rcases o with ⟨j,o⟩
  funext z
  rw [Matrix.col_apply]
  change blockDiagonal p.1 z (ownerSel eb ⟨j,o⟩) = _
  rw [raw_owner]
  by_cases h : z.2 = j <;> simp [ownerFirst,ownerSecond,product,h]

theorem raw_velocity_at_owner (o : Outputs O) (i : Outputs (Direction es O D L)) :
    ∃ u v, ((rawChart es eb p).owner i).col (ownerSel eb o) =
      productVelocity (ownerFirst eb p o) u (ownerSecond K o) v := by
  rcases i with ⟨j,s⟩
  rcases s with w|⟨a,b⟩|o'|g
  · refine ⟨0,0,?_⟩
    funext z
    simp [rawChart,productVelocity,product]
  · by_cases h : o=⟨j,a⟩
    · subst o
      refine ⟨Pi.single b 1,0,?_⟩
      funext z
      change oneSlot (eb j (.inl a),j) (axisProduct (Pi.single b (1:K)) j) z
        (eb j (.inl a),j) = _
      simp [oneSlot,axisProduct_literal,productVelocity,product,ownerSecond]
    · have ht : ownerSel eb o ≠ (eb j (.inl a),j) :=
        fun he => h ((ownerSel eb).injective (show ownerSel eb o = ownerSel eb ⟨j,a⟩ from he))
      refine ⟨0,0,?_⟩
      funext z
      simp [rawChart,oneSlot,ht,productVelocity,product]
  · by_cases h : o=o'
    · subst o'
      refine ⟨0,Pi.single j 1,?_⟩
      funext z
      change oneSlot (ownerSel eb o) (axisProduct (ownerFirst eb p o) j) z (ownerSel eb o) = _
      simp [oneSlot,axisProduct_literal,productVelocity,product]
    · have ht : ownerSel eb o ≠ (eb o'.1 (.inl o'.2),o'.1) :=
        fun he => h ((ownerSel eb).injective (show ownerSel eb o = ownerSel eb o' from he))
      refine ⟨0,0,?_⟩
      funext z
      simp [rawChart,oneSlot,ht,productVelocity,product]
  · refine ⟨0,0,?_⟩
    funext z
    simp [rawChart,productVelocity,product]

theorem genuine_product_arc (z : Outputs (Direction es O D L) → K) :
    ∃ B : Matrix (Rim H L C) (Rim H L C) K[X],
        pCoeff 0 B = (rawChart es eb p).basis ∧
        pCoeff 1 B = ∑ i,z i • (rawChart es eb p).owner i ∧
        ∀ t, productColumns (ownerSel eb) (B.map (evalRingHom t)) := by
  apply lift_product_velocity
  intro o
  obtain ⟨u,v,hv⟩ := sum_product_velocity _ z _ _ _ (raw_velocity_at_owner es eb p o)
  exact ⟨_,_,u,v,raw_base_owner es eb p o,hv⟩

#print axioms genuine_product_arc
end
end RectangularH3.Projective
