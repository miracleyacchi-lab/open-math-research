import RectOpen
namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart AlignedSingleProduct
open scoped BigOperators
noncomputable section
variable {A G B D I : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype I]

abbrev paths (A G : Type) := binaryLength (A:=A) (G:=G)

def fill : Matrix A D ℂ →ₗ[ℂ] Residual (paths A G) (paths B D) where
  toFun Z := floorZeroResidual Z
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    rcases i with ⟨a|g,i⟩ <;> rcases j with ⟨b|d,j⟩ <;>
      simp [floorZeroResidual,floorZeroFill]
  map_smul' r X := by
    apply Subtype.ext
    ext i j
    rcases i with ⟨a|g,i⟩ <;> rcases j with ⟨b|d,j⟩ <;>
      simp [floorZeroResidual,floorZeroFill]

def coordinates : Matrix A D ℂ ≃ₗ[ℂ] Residual (paths A G) (paths B D) :=
  LinearEquiv.ofBijective (fill (G:=G) (B:=B)) (by
    have inj : Function.Injective (fill (A:=A) (G:=G) (B:=B) (D:=D)) := by
      intro X Y e
      ext a d
      exact congrArg (fun v : Residual (paths A G) (paths B D) =>
        v.val (highInput a) (lowOutput d)) e
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [floor_zero_residual_dimension,Module.finrank_matrix,Module.finrank_self,mul_one])).mp inj⟩)

def blocks (L : Matrix G (Input (paths A G)) ℂ) : Matrix G A ℂ :=
  fun g a => L g (highInput a)

def across (N : Matrix (Output (paths B D)) (Input (paths B D)) ℂ) : Matrix D B ℂ :=
  fun d b => N (lowOutput d) (highInput b)

omit [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] in
theorem restrict_one (L : Matrix G (Input (paths A G)) ℂ)
    (N : Matrix (Output (paths B D)) (Input (paths B D)) ℂ) (Z : Matrix A D ℂ) (g : G) (b : B) :
    (L * floorZeroFill (B:=B) (G:=G) Z * N) g (highInput b) = (blocks L * Z * across N) g b := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ a:A,∑ i:Fin 1,L g ⟨.inl a,i⟩ * (floorZeroFill (B:=B) (G:=G) Z*N) ⟨.inl a,i⟩ (highInput b))+
    (∑ u:G,∑ i:Fin 0,L g ⟨.inr u,i⟩ * (floorZeroFill (B:=B) (G:=G) Z*N) ⟨.inr u,i⟩ (highInput b))=_
  simp only [Fin.sum_univ_one,Fin.sum_univ_zero,Finset.sum_const_zero,add_zero]
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply congrArg (L g (highInput a) * ·)
  rw [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type,Matrix.mul_apply]
  change (∑ c:B,∑ i:Fin 2,(0:ℂ) * N ⟨.inl c,i⟩ (highInput b))+
    (∑ d:D,∑ i:Fin 1,Z a d * N ⟨.inr d,i⟩ (highInput b))=_
  simp only [zero_mul,Finset.sum_const_zero,zero_add,Fin.sum_univ_one]
  rfl

variable (L : I → Matrix G (Input (paths A G)) ℂ) (lam : I → ℂ)
  (p : Param (paths B D) → ℂ)

def projected : Matrix A D ℂ →ₗ[ℂ] (G × B → ℂ) :=
  let P : (G × Input (paths B D) → ℂ) →ₗ[ℂ] (G × B → ℂ) :=
    { toFun := fun v q => v (q.1,highInput q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  P.comp ((jointRepair (paths A G) (paths B D) L lam p).comp fill)

theorem projected_apply (Z : Matrix A D ℂ) (g : G) (b : B) :
    projected L lam p Z (g,b) =
      ∑ i, (blocks (L i)*Z*across (actualPoleMoment (paths B D) p (lam i))) g b := by
  change jointRepair (paths A G) (paths B D) L lam p (floorZeroResidual Z)
    (g,highInput b) = _
  rw [jointRepair,LinearMap.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    restrict_one (L i) (actualPoleMoment (paths B D) p (lam i)) Z g b

theorem nullity :
    finrank ℂ (LinearMap.ker (projected L lam p)) =
      finrank ℂ (LinearMap.ker (jointRepair (paths A G) (paths B D) L lam p)) := by
  let R := jointRepair (paths A G) (paths B D) L lam p
  let E : Matrix A D ℂ ≃ₗ[ℂ] Residual (paths A G) (paths B D) := coordinates
  have e : LinearMap.ker (projected L lam p) = (LinearMap.ker R).comap E.toLinearMap := by
    ext Z
    rw [Submodule.mem_comap,LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro he
      funext q
      rcases q with ⟨g,⟨b|d,i⟩⟩
      · have hi : i=(0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
        subst i
        exact congrFun he (g,b)
      · exact Fin.elim0 i
    · intro he
      funext q
      exact congrFun he (q.1,highInput q.2)
  rw [e]
  exact (E.ofSubmodule' (LinearMap.ker R)).finrank_eq

def ReducedData (a g u d : ℕ) : Prop :=
  ∃ n : ℕ, ∃ lam : Fin n → ℂ, Function.Injective lam ∧ (∀ i,lam i≠0) ∧
  ∃ L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ,
    LeftOpen (B:=Fin u) (D:=Fin d) L lam ∧
    ∃ p : Param (paths (Fin u) (Fin d)) → ℂ,
      MvPolynomial.eval p (jointRegular (paths (Fin u) (Fin d)) lam)≠0 ∧
      finrank ℂ (LinearMap.ker (projected L lam p)) ≤ 4*u+d

theorem nodes (u d : ℕ) :
    Fintype.card (Nodes (paths (Fin u) (Fin d))) = 4*u+d := by
  change Fintype.card (Index (paths (Fin u) (Fin d)) 0) = _
  rw [UnequalFloorWitness.index_card]
  simp [paths,binaryLength,Fintype.sum_sum_type]
  omega

theorem reduce (a g u d : ℕ) : ReducedData a g u d ↔ JointWitness.Data a g u d := by
  unfold ReducedData JointWitness.Data
  simp only [nullity,← nodes]

end
noncomputable section
open LocalParameters PartialTangent DenseSupportWitness OrderedPathWitness
  BinaryDetector DirectCapacity SelectedPole JointWitness
def Ready (b T q p : ℕ) : Prop :=
  ReducedData (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat

theorem exact_of_reduced
    (higher:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c→EqualResidual b c→OverCapacity b c →
      ¬ Short b c→ ComplexWitness b c (expected b c))
    (binary:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c→EqualResidual b c→OverCapacity b c →
      Short b c→expected b c < cost b c (expected b c) (expected b c) →
      Ready b c (expected b c) (expected b c))
    (narrow:∀ b T q p:ℕ, NarrowChart b T q p →
       Unbalanced T p→(p:ℤ)<a0 b q*D T p→Ready b T q p):H2Exact := by
  apply exact_of_joint higher
  · intro b c hb hs hc ho h₁ h₂ h₃ h₄ h₅
    exact (reduce _ _ _ _).mp (binary b c hb hs hc ho h₁ h₂ h₃ h₄ h₅)
  · intro b T q p h hu h₁
    exact (reduce _ _ _ _).mp (narrow b T q p h hu h₁)
end
end ResearchVerification.Friedland.RectH2.PoleCompression
