import ResearchVerification.Friedland.RectH2.SecondaryArithmetic

/-! Paper §2(b), the exact fixed-map rank-nullity identity behind
Kronecker castling. This does not yet prove the generic realization
of both subspaces by free Kronecker stacks. -/
namespace ResearchVerification.Friedland.RectH2.CastlingIdentity

open Module

variable {E F : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]

/-- Both restricted kernels are exactly ker(A) ∩ I. Construct the
linear isomorphism by interchanging the two membership proofs. -/
noncomputable def intersectionEquiv (A : E →ₗ[ℂ] F) (I : Submodule ℂ E) :
    LinearMap.ker (A.domRestrict I) ≃ₗ[ℂ]
      LinearMap.ker (I.mkQ.domRestrict (LinearMap.ker A)) where
  toFun x := by
    have hA : A (x.val.val)=0 := LinearMap.mem_ker.mp x.property
    have hI : x.val.val ∈ LinearMap.ker I.mkQ := by
      rw [Submodule.ker_mkQ]
      exact x.val.property
    exact ⟨⟨x.val.val,LinearMap.mem_ker.mpr hA⟩,
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hI)⟩
  invFun x := by
    have hI : x.val.val ∈ LinearMap.ker I.mkQ :=
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)
    rw [Submodule.ker_mkQ] at hI
    exact ⟨⟨x.val.val,hI⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.val.property)⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Exact castling identity before making any genericity assertion.
I is the actual image of the stacked input map and A the actual
concatenated output map. The quotient is by I, not a free extra matrix. -/
theorem fixed_rank_identity [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] F) (I : Submodule ℂ E) :
    finrank ℂ (LinearMap.range (A.domRestrict I))+
      finrank ℂ (LinearMap.ker A) =
    finrank ℂ I+
      finrank ℂ (LinearMap.range (I.mkQ.domRestrict (LinearMap.ker A))) := by
  have h₁ := (A.domRestrict I).finrank_range_add_finrank_ker
  have h₂ := (I.mkQ.domRestrict (LinearMap.ker A)).finrank_range_add_finrank_ker
  have h₃ := (intersectionEquiv A I).finrank_eq
  omega

/-- The signed NH-dF+reflected-rank formula in the canonical proof. -/
theorem fixed_castling [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] F) (I : Submodule ℂ E)
    (N H d Fdim : ℕ)
    (hI : finrank ℂ I=N*H)
    (hK : finrank ℂ (LinearMap.ker A)=d*Fdim) :
    (finrank ℂ (LinearMap.range (A.domRestrict I)):ℤ) =
      (N:ℤ)*H-(d:ℤ)*Fdim+
        (finrank ℂ (LinearMap.range (I.mkQ.domRestrict (LinearMap.ker A))):ℤ) := by
  have h := fixed_rank_identity A I
  rw [hI,hK] at h
  have hz :
      (finrank ℂ (LinearMap.range (A.domRestrict I)):ℤ)+(d:ℤ)*Fdim =
        (N:ℤ)*H+(finrank ℂ (LinearMap.range (I.mkQ.domRestrict (LinearMap.ker A))):ℤ) := by
    exact_mod_cast h
  linarith only [hz]

/-- The smaller outer cut transforms to the smaller reflected cut,
without assuming that a free Kronecker sum attains either bound. -/
theorem reflected_outer_cut (W N n F H d e : ℤ)
    (hn : n=W*N-d) (hH : H=W*F-e) :
    min (N*H) (n*F)-(N*H-d*F)=min (d*F) (N*e) := by
  have h₁ : n*F-(N*H-d*F)=N*e := by rw [hn,hH]; ring
  by_cases h : N*H ≤ n*F
  · have h₂ : d*F ≤ N*e := by nlinarith only [h,h₁]
    rw [min_eq_left h,min_eq_left h₂]
    ring
  · have h' : n*F ≤ N*H := le_of_lt (lt_of_not_ge h)
    have h₂ : N*e ≤ d*F := by nlinarith only [h',h₁]
    rw [min_eq_right h',min_eq_right h₂]
    exact h₁

/-- The augmented map used in the finite cofactor transfer has
image I + ker A. Apply the already proved fixed castling identity
to this subspace, rather than constructing a quotient basis again. -/
theorem augmented_range_rank [FiniteDimensional ℂ E]
    (A : E →ₗ[ℂ] F) (I : Submodule ℂ E) :
    finrank ℂ ↥(I ⊔ LinearMap.ker A) =
      finrank ℂ (LinearMap.range (A.domRestrict I)) +
        finrank ℂ (LinearMap.ker A) := by
  let J : Submodule ℂ E := I ⊔ LinearMap.ker A
  have hzero : J.mkQ.domRestrict (LinearMap.ker A) = 0 := by
    ext x
    change J.mkQ x.val = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact (le_sup_right : LinearMap.ker A ≤ J) x.property
  have hRange : LinearMap.range (A.domRestrict J) =
      LinearMap.range (A.domRestrict I) := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp v.property
      refine ⟨⟨a,ha⟩,?_⟩
      change A a = A v.val
      rw [← he,map_add,LinearMap.mem_ker.mp hb,add_zero]
    · rintro ⟨v,rfl⟩
      exact ⟨⟨v.val,(le_sup_left : I ≤ J) v.property⟩,rfl⟩
  have h := fixed_rank_identity A J
  rw [hRange,hzero,LinearMap.range_zero,finrank_bot,add_zero] at h
  exact h.symm

section FiniteCofactors
open Matrix
variable {N D M : Type} [Fintype N] [Fintype D] [DecidableEq D]

/-- The original structured relation-space construction, with the
denominator cleared by the adjugate. This expression works over
the polynomial ring as well as at any complex specialization. -/
noncomputable def cofactorRows {R : Type} [CommRing R]
    (K : Matrix N D R) (J : Matrix D N R) (S : Matrix M N R) :
    Matrix M N R :=
  (J*K).det • S - S*K*(J*K).adjugate*J

/-- Each cofactor row annihilates the given relation matrix, including
at singular parameter values. No rational inverse or genericity is
required for the identity. -/
theorem cofactorRows_mul {R : Type} [CommRing R]
    (K : Matrix N D R) (J : Matrix D N R) (S : Matrix M N R) :
    cofactorRows K J S * K = 0 := by
  have h : (S*K*(J*K).adjugate*J)*K =
      (J*K).det • (S*K) := by
    calc
      _ = (S*K)*((J*K).adjugate*(J*K)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  rw [cofactorRows,Matrix.sub_mul,Matrix.smul_mul,h,sub_self]

/-- At the explicit Vandermonde witness the chosen minor is one
and the original rows are already annihilating. The cofactor
family therefore specializes to that very same witness. -/
theorem cofactorRows_at_witness {R : Type} [CommRing R]
    (K : Matrix N D R) (J : Matrix D N R) (S : Matrix M N R)
    (hS : S*K=0) (hJ : (J*K).det=1) :
    cofactorRows K J S = S := by
  rw [cofactorRows,hS,hJ,one_smul,Matrix.zero_mul,Matrix.zero_mul,sub_zero]

end FiniteCofactors

#print axioms augmented_range_rank
#print axioms cofactorRows_mul
#print axioms cofactorRows_at_witness
#print axioms intersectionEquiv
#print axioms fixed_rank_identity
#print axioms fixed_castling
#print axioms reflected_outer_cut
end ResearchVerification.Friedland.RectH2.CastlingIdentity
