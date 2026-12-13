import ResearchVerification.Friedland.RectH2.SecondaryArithmetic
import Mathlib.LinearAlgebra.Vandermonde
import ResearchVerification.Friedland.RectH2.GenericRankOpen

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

section AugmentedComposition
variable {X Y : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- Apply the augmented-image identity directly to two linear maps.
The relation map K may be any parametrization of the actual kernel.
In particular, the augmented domain need not be a direct sum of
independent images. -/
theorem augmented_composition_rank [FiniteDimensional ℂ E]
    (A : E →ₗ[ℂ] F) (B : X →ₗ[ℂ] E) (K : Y →ₗ[ℂ] E)
    (hK : LinearMap.range K = LinearMap.ker A) :
    finrank ℂ (LinearMap.range (B.coprod K)) =
      finrank ℂ (LinearMap.range (A.comp B)) +
        finrank ℂ (LinearMap.range K) := by
  have hr : LinearMap.range (A.domRestrict (LinearMap.range B)) =
      LinearMap.range (A.comp B) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := x.property
      refine ⟨y,?_⟩
      change A (B y) = A x.val
      rw [hy]
    · rintro ⟨x,rfl⟩
      exact ⟨⟨B x,⟨x,rfl⟩⟩,rfl⟩
  rw [LinearMap.range_coprod,hK,augmented_range_rank,hr]

end AugmentedComposition

section KernelRank
open Matrix
variable {I N D : Type} [Fintype N] [Fintype D]

/-- Equality of the actual image and kernel follows from annihilation
and complementary ranks. This is the exact finite-dimensional
step in the polynomial cofactor construction. -/
theorem range_eq_ker_of_rank_sum (W : Matrix I N ℂ) (K : Matrix N D ℂ)
    (hzero : W*K=0) (hr : W.rank+K.rank=Fintype.card N) :
    LinearMap.range K.mulVecLin=LinearMap.ker W.mulVecLin := by
  have hle : LinearMap.range K.mulVecLin ≤ LinearMap.ker W.mulVecLin := by
    rintro v ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change W.mulVec (K.mulVec u)=0
    rw [Matrix.mulVec_mulVec,hzero,Matrix.zero_mulVec]
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h := W.mulVecLin.finrank_range_add_finrank_ker
  change W.rank+finrank ℂ (LinearMap.ker W.mulVecLin)=
    finrank ℂ (N → ℂ) at h
  rw [Module.finrank_fintype_fun_eq_card] at h
  change K.rank=finrank ℂ (LinearMap.ker W.mulVecLin)
  omega

end KernelRank

section StructuredCofactors
open Matrix
open scoped BigOperators
variable {I N D : Type} [Fintype N]
variable {R : Type} [CommRing R]

/-- Evaluation of the three coefficient blocks of the original
polynomial relation matrix, at one fixed node. -/
def evaluateThree (z : R) (K : Matrix (Fin 3 × N) D R) :
    Matrix N D R :=
  fun k j => ∑ t : Fin 3, z ^ (t : ℕ) * K (t,k) j

/-- The actual concatenated stack [U, LU, L²U], with degree as
the first column index. The same row of U is used in all blocks. -/
def structuredStack (z : I → R) (U : Matrix I N R) :
    Matrix I (Fin 3 × N) R :=
  fun i a => z i ^ (a.1 : ℕ) * U i a.2

/-- Row evaluation is exactly the product by the concatenated
structured stack, with no independent block entries. -/
theorem structuredStack_mul_apply (z : I → R) (U : Matrix I N R)
    (K : Matrix (Fin 3 × N) D R) (i : I) (j : D) :
    (structuredStack z U * K) i j =
      ∑ k : N, U i k * evaluateThree (z i) K k j := by
  classical
  simp only [Matrix.mul_apply, structuredStack, evaluateThree,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro t _
  ring

variable [Fintype D] [DecidableEq D]

/-- Original finite cofactor construction, applied separately at
each of the fixed nodes but to the very same coefficient matrix K. -/
noncomputable def structuredCofactorU (z : I → R)
    (K : Matrix (Fin 3 × N) D R) (J : Matrix D N R)
    (S : Matrix I N R) : Matrix I N R :=
  fun i j =>
    cofactorRows (evaluateThree (z i) K) J
      (fun (_ : Unit) k => S i k) () j

/-- The row-wise adjugate identities imply the global identity
W(K) K = 0 over any commutative ring, in particular over the
polynomial parameter ring. No invertibility is assumed. -/
theorem structuredCofactor_annihilates (z : I → R)
    (K : Matrix (Fin 3 × N) D R) (J : Matrix D N R)
    (S : Matrix I N R) :
    structuredStack z (structuredCofactorU z K J S) * K = 0 := by
  classical
  ext i j
  rw [structuredStack_mul_apply]
  have h := cofactorRows_mul (evaluateThree (z i) K) J
    (fun (_ : Unit) k => S i k)
  have h' := congrArg (fun A : Matrix Unit D R => A () j) h
  simpa only [Matrix.mul_apply, Matrix.zero_apply, structuredCofactorU] using h'

/-- At the original fixed-node witness, the cofactor construction
specializes to the original rows, including the empty relation
space case. The determinant condition is the original selector. -/
theorem structuredCofactor_at_witness (z : I → R)
    (K : Matrix (Fin 3 × N) D R) (J : Matrix D N R)
    (S : Matrix I N R)
    (hS : structuredStack z S * K = 0)
    (hJ : ∀ i, (J * evaluateThree (z i) K).det = 1) :
    structuredCofactorU z K J S = S := by
  classical
  ext i j
  let A : Matrix Unit N R := Matrix.of (fun (_ : Unit) (k : N) => S i k)
  have hz : A * evaluateThree (z i) K = 0 := by
    ext u v
    have h := congrArg (fun B : Matrix I D R => B i v) hS
    change (structuredStack z S * K) i v = 0 at h
    rw [structuredStack_mul_apply] at h
    simpa only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] using h
  exact congrArg (fun B : Matrix Unit N R => B () j)
    (cofactorRows_at_witness (evaluateThree (z i) K) J A hz (hJ i))

end StructuredCofactors

section InitialVandermondeBlock
open Matrix
open scoped BigOperators

/-- The selected 2d+3 columns of the original first Vandermonde block:
(0,j),(1,j) for 0 ≤ j ≤ d, followed by (2,d). -/
def initialSelectedColumn (d : ℕ) (j : Fin (2*d+3)) :
    Fin 3 × Fin (d+1) :=
  if h : j.val < 2*(d+1) then
    (⟨j.val % 2, by omega⟩, ⟨j.val / 2, by omega⟩)
  else
    (⟨2, by decide⟩, ⟨d, by omega⟩)

theorem initialSelectedColumn_degree (d : ℕ) (j : Fin (2*d+3)) :
    (initialSelectedColumn d j).1.val +
      2*(initialSelectedColumn d j).2.val = j.val := by
  unfold initialSelectedColumn
  split <;> dsimp <;> omega

/-- First group of the original fixed-node witness:
rho(s)=(1,-s²,...,(-s²)^d). -/
noncomputable def initialFirstBlock (d : ℕ) (z : Fin (2*d+3) → ℂ) :
    Matrix (Fin (2*d+3)) (Fin (d+1)) ℂ :=
  fun i k => (-1 : ℂ)^k.val * z i^(2*k.val)

/-- The exact selected-column entry is a Vandermonde entry
times the nonzero column sign. -/
theorem initialFirstBlock_selected_entry (d : ℕ)
    (z : Fin (2*d+3) → ℂ) (i j : Fin (2*d+3)) :
    structuredStack z (initialFirstBlock d z) i
        (initialSelectedColumn d j) =
      (-1 : ℂ)^(initialSelectedColumn d j).2.val * z i^j.val := by
  let a := initialSelectedColumn d j
  change z i^a.1.val * ((-1 : ℂ)^a.2.val * z i^(2*a.2.val)) =
    (-1 : ℂ)^a.2.val * z i^j.val
  calc
    _ = (-1 : ℂ)^a.2.val * (z i^a.1.val * z i^(2*a.2.val)) := by ring
    _ = _ := by rw [← pow_add, show a.1.val + 2*a.2.val = j.val from
      initialSelectedColumn_degree d j]

/-- The original polynomial relation s² e_j + e_(j+1)
is annihilated on every first-group row, without genericity. -/
theorem initialFirstBlock_relation (d : ℕ) (z : Fin (2*d+3) → ℂ)
    (i : Fin (2*d+3)) (j : Fin d) :
    initialFirstBlock d z i j.castSucc * z i^2 +
      initialFirstBlock d z i j.succ = 0 := by
  change (-1 : ℂ)^j.val * z i^(2*j.val) * z i^2 +
    (-1 : ℂ)^(j.val+1) * z i^(2*(j.val+1)) = 0
  rw [pow_succ (-1 : ℂ) j.val,
    show 2*(j.val+1) = 2*j.val+2 by omega, pow_add]
  ring

/-- Independence of all 2d+3 rows of the first block for arbitrary
distinct fixed nodes. This is the actual selected Vandermonde
minor argument, not a numerical check or a generic rank hypothesis. -/
theorem initialFirstBlock_row_independent (d : ℕ)
    (z : Fin (2*d+3) → ℂ) (hz : Function.Injective z)
    (v : Fin (2*d+3) → ℂ)
    (h : ∀ a : Fin 3 × Fin (d+1),
      (∑ i, v i * structuredStack z (initialFirstBlock d z) i a) = 0) :
    v = 0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz
  intro j
  have hj := h (initialSelectedColumn d j)
  simp only [initialFirstBlock_selected_entry] at hj
  have hh : (-1 : ℂ)^(initialSelectedColumn d j).2.val *
      (∑ i, v i * z i^j.val) = 0 := by
    calc
      _ = ∑ i, v i *
          ((-1 : ℂ)^(initialSelectedColumn d j).2.val * z i^j.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := hj
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))

end InitialVandermondeBlock

section FullInitialWitness
open Matrix
open scoped BigOperators

/-- Original fixed-node witness, including all the disjoint three-row
Vandermonde blocks. The extra coordinates may have any finite index
type, including the empty type. -/
noncomputable def initialFullU (d : ℕ) {G : Type} [DecidableEq G]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) :
    Matrix (Fin (2*d+3) ⊕ (G × Fin 3)) (Fin (d+1) ⊕ G) ℂ :=
  fun i k => match i,k with
    | .inl i,.inl k => initialFirstBlock d (fun t => z (.inl t)) i k
    | .inr (g,_),.inr h => if g=h then 1 else 0
    | _,_ => 0

/-- The actual global stack has independent rows: each first-group
column sees only the first group, and each extra coordinate sees
exactly its three-row Vandermonde block. -/
theorem initialFullStack_row_independent (d : ℕ) {G : Type}
    [Fintype G] [DecidableEq G]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) (hz : Function.Injective z)
    (v : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ)
    (h : ∀ a : Fin 3 × (Fin (d+1) ⊕ G),
      (∑ i, v i * structuredStack z (initialFullU d z) i a) = 0) :
    v = 0 := by
  classical
  have hl : (fun i : Fin (2*d+3) => v (.inl i)) = 0 := by
    apply initialFirstBlock_row_independent d (fun i => z (.inl i))
      (fun i j hij => Sum.inl.inj (hz hij))
    intro a
    have hh := h (a.1,.inl a.2)
    simpa [Fintype.sum_sum_type, structuredStack, initialFullU] using hh
  have hr (g : G) : (fun i : Fin 3 => v (.inr (g,i))) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i : Fin 3 => z (.inr (g,i)))
      (fun i j hij => congrArg Prod.snd (Sum.inr.inj (hz hij)))
    intro t
    have hh := h (t,.inr g)
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hh
    have hzero : (∑ i : Fin (2*d+3), v (.inl i) *
        structuredStack z (initialFullU d z) (.inl i) (t,.inr g)) = 0 := by
      simp [structuredStack,initialFullU]
    rw [hzero,zero_add,Finset.sum_eq_single g] at hh
    · simpa [structuredStack,initialFullU] using hh
    · intro g' _ hne
      simp [structuredStack,initialFullU,hne]
    · simp
  funext i
  cases i with
  | inl i => exact congrFun hl i
  | inr i => exact congrFun (hr i.1) i.2

/-- Convert the above row-independence statement into an exact matrix
rank by rank-nullity on the transpose. -/
theorem rank_eq_height_of_row_independent {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ)
    (h : ∀ v : I → ℂ, (∀ j, (∑ i, v i * A i j) = 0) → v = 0) :
    A.rank = Fintype.card I := by
  classical
  have hk : LinearMap.ker A.transpose.mulVecLin = ⊥ := by
    apply le_antisymm
    · intro v hv
      have hv' : A.transpose.mulVec v = 0 := LinearMap.mem_ker.mp hv
      have hh : ∀ j, (∑ i, v i * A i j) = 0 := by
        intro j
        have hj := congrFun hv' j
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
      rw [h v hh]
      exact Submodule.zero_mem _
    · exact bot_le
  have hd := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  change A.transpose.rank + finrank ℂ (LinearMap.ker A.transpose.mulVecLin) =
    finrank ℂ (I → ℂ) at hd
  rw [hk,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,
    Matrix.rank_transpose] at hd
  exact hd

/-- The full row rank of the original fixed-node concatenation, for
all d and every number of extra coordinates. -/
theorem initialFullStack_rank (d : ℕ) {G : Type}
    [Fintype G] [DecidableEq G]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) (hz : Function.Injective z) :
    (structuredStack z (initialFullU d z)).rank = 2*d+3+3*Fintype.card G := by
  rw [rank_eq_height_of_row_independent _ (fun v => initialFullStack_row_independent d z hz v)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

end FullInitialWitness

section InitialRelationWitness
open Matrix
open scoped BigOperators

/-- The coefficient matrix of the paper's d relation columns
s² e_j + e_(j+1). Extra coordinates are identically zero. -/
noncomputable def initialRelation (d : ℕ) (G : Type) :
    Matrix (Fin 3 × (Fin (d+1) ⊕ G)) (Fin d) ℂ :=
  fun a j => match a.2 with
    | .inl k => (if a.1=0 ∧ k=j.succ then 1 else 0) +
        (if a.1=2 ∧ k=j.castSucc then 1 else 0)
    | .inr _ => 0

theorem initialRelation_eval_left (d : ℕ) (G : Type) (z : ℂ)
    (k : Fin (d+1)) (j : Fin d) :
    evaluateThree z (initialRelation d G) (.inl k) j =
      (if k=j.succ then 1 else 0) +
        z^2*(if k=j.castSucc then 1 else 0) := by
  simp [evaluateThree,initialRelation,Fin.sum_univ_three]

theorem initialRelation_eval_right (d : ℕ) (G : Type) (z : ℂ)
    (g : G) (j : Fin d) :
    evaluateThree z (initialRelation d G) (.inr g) j = 0 := by
  simp [evaluateThree,initialRelation]

/-- The exact fixed selector of rows 1,...,d, as in the paper. -/
noncomputable def initialSelector (d : ℕ) (G : Type) :
    Matrix (Fin d) (Fin (d+1) ⊕ G) ℂ :=
  fun i k => match k with
    | .inl k => if k=i.succ then 1 else 0
    | .inr _ => 0

theorem initialSelector_mul_apply (d : ℕ) {G : Type} [Fintype G]
    (z : ℂ) (i j : Fin d) :
    (initialSelector d G * evaluateThree z (initialRelation d G)) i j =
      (if i.succ=j.succ then 1 else 0) +
        z^2*(if i.succ=j.castSucc then 1 else 0) := by
  classical
  calc
    _ = evaluateThree z (initialRelation d G) (.inl i.succ) j := by
      simp [Matrix.mul_apply,Fintype.sum_sum_type,initialSelector,ite_mul]
    _ = _ := initialRelation_eval_left d G z i.succ j

/-- The chosen d-square minor is unit upper triangular, even
when d=0. This is precisely the fixed cofactor specialization
condition, not an abstract invertibility assumption. -/
theorem initialSelector_det (d : ℕ) {G : Type} [Fintype G]
    (z : ℂ) :
    (initialSelector d G * evaluateThree z (initialRelation d G)).det = 1 := by
  classical
  let M := initialSelector d G * evaluateThree z (initialRelation d G)
  have htri : M.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hval : j.val < i.val := hij
    have h₁ : i.succ ≠ j.succ := by
      intro he
      have H := congrArg Fin.val he
      simp only [Fin.val_succ] at H
      omega
    have h₂ : i.succ ≠ j.castSucc := by
      intro he
      have H := congrArg Fin.val he
      simp only [Fin.val_succ,Fin.val_castSucc] at H
      omega
    change (initialSelector d G * evaluateThree z (initialRelation d G)) i j = 0
    rw [initialSelector_mul_apply]
    simp [h₁,h₂]
  have hdiag (i : Fin d) : M i i = 1 := by
    have h₂ : i.succ ≠ i.castSucc := by
      intro he
      have H := congrArg Fin.val he
      simp only [Fin.val_succ,Fin.val_castSucc] at H
      omega
    change (initialSelector d G * evaluateThree z (initialRelation d G)) i i = 1
    rw [initialSelector_mul_apply]
    simp [h₂]
  change M.det=1
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

/-- The original fixed-node U annihilates all d relation columns
after concatenation. The extra blocks contribute zero because
the relation columns have no extra coordinates. -/
theorem initialFullStack_annihilates (d : ℕ) {G : Type}
    [Fintype G] [DecidableEq G]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) :
    structuredStack z (initialFullU d z) * initialRelation d G = 0 := by
  classical
  ext i j
  rw [structuredStack_mul_apply]
  change (∑ k : Fin (d+1) ⊕ G, initialFullU d z i k *
    evaluateThree (z i) (initialRelation d G) k j) = 0
  cases i with
  | inl i =>
    rw [Fintype.sum_sum_type]
    simp only [initialRelation_eval_left,initialRelation_eval_right,initialFullU,
      mul_zero,Finset.sum_const_zero,add_zero]
    calc
      _ = initialFirstBlock d (fun t => z (.inl t)) i j.succ +
          initialFirstBlock d (fun t => z (.inl t)) i j.castSucc * z (.inl i)^2 := by
        simp [mul_add,mul_ite,Finset.sum_add_distrib]
      _ = 0 := by
        simpa only [add_comm] using
          initialFirstBlock_relation d (fun t => z (.inl t)) i j
  | inr i =>
    rw [Fintype.sum_sum_type]
    simp [initialFullU,initialRelation_eval_left,initialRelation_eval_right]

/-- Consequently the cofactor family at the actual paper witness
is exactly the original matrix, with no remaining selector or
annihilator hypothesis. -/
theorem initialFullCofactor_at_witness (d : ℕ) {G : Type}
    [Fintype G] [DecidableEq G]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) :
    structuredCofactorU z (initialRelation d G) (initialSelector d G)
      (initialFullU d z) = initialFullU d z := by
  apply structuredCofactor_at_witness
  · exact initialFullStack_annihilates d z
  · intro i
    exact initialSelector_det d (z i)

end InitialRelationWitness

section InitialColumnRanks
open Matrix
open scoped BigOperators

/-- The column-rank version of the already implemented row criterion. -/
theorem rank_eq_width_of_column_independent {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ)
    (h : ∀ v : J → ℂ, (∀ i, (∑ j, A i j * v j) = 0) → v = 0) :
    A.rank = Fintype.card J := by
  calc
    A.rank = A.transpose.rank := (Matrix.rank_transpose A).symm
    _ = Fintype.card J := by
      apply rank_eq_height_of_row_independent
      intro v hv
      apply h v
      intro i
      simpa only [Matrix.transpose_apply,mul_comm] using hv i

/-- The leading coefficient block contains an actual identity minor. -/
theorem initialRelation_degreeTwo (d : ℕ) (G : Type) (i j : Fin d) :
    initialRelation d G (2,.inl i.castSucc) j = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp [initialRelation]
  · have hne : i.castSucc ≠ j.castSucc := by
      intro he
      apply h
      exact Fin.ext (congrArg (fun k : Fin (d+1) => k.val) he)
    simp [initialRelation,h,hne]

theorem initialRelation_degreeTwo_mulVec (d : ℕ) (G : Type)
    (v : Fin d → ℂ) (i : Fin d) :
    (initialRelation d G).mulVec v (2,.inl i.castSucc) = v i := by
  classical
  rw [Matrix.mulVec,dotProduct]
  simp [initialRelation_degreeTwo,ite_mul]

/-- Full column rank of the relation matrix, including d=0. -/
theorem initialRelation_rank (d : ℕ) {G : Type} [Fintype G] :
    (initialRelation d G).rank=d := by
  classical
  rw [rank_eq_width_of_column_independent]
  · exact Fintype.card_fin d
  · intro v hv
    funext i
    have hi := hv (2,.inl i.castSucc)
    change (initialRelation d G).mulVec v (2,.inl i.castSucc)=0 at hi
    rwa [initialRelation_degreeTwo_mulVec] at hi

/-- The actual kernel of the full original stack is exactly the
image of its d polynomial relation columns. -/
theorem initialFullStack_kernel (d : ℕ) {G : Type}
    [Fintype G] [DecidableEq G]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) (hz : Function.Injective z) :
    LinearMap.range (initialRelation d G).mulVecLin =
      LinearMap.ker (structuredStack z (initialFullU d z)).mulVecLin := by
  apply range_eq_ker_of_rank_sum
  · exact initialFullStack_annihilates d z
  · rw [initialFullStack_rank d z hz,initialRelation_rank]
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    omega

/-- A constant polynomial in the relation space is zero, since its
leading block is an identity minor. Consequently U itself has full
column rank. This uses the original relation witness and rank-nullity
instead of separately selecting nodes with distinct squares; it
works for every injective complex node tuple of the original size. -/
theorem initialFullU_rank (d : ℕ) {G : Type}
    [Fintype G] [DecidableEq G]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) (hz : Function.Injective z) :
    (initialFullU d z).rank=d+1+Fintype.card G := by
  classical
  rw [rank_eq_width_of_column_independent]
  · simp [Fintype.card_sum]
  · intro v hv
    let v0 : Fin 3 × (Fin (d+1) ⊕ G) → ℂ :=
      fun a => if a.1=0 then v a.2 else 0
    have hzero : (structuredStack z (initialFullU d z)).mulVec v0=0 := by
      funext i
      change (∑ a : Fin 3 × (Fin (d+1) ⊕ G),
        structuredStack z (initialFullU d z) i a * v0 a)=0
      rw [Fintype.sum_prod_type,Fin.sum_univ_three]
      simpa [structuredStack,v0] using hv i
    have hm : v0 ∈ LinearMap.range (initialRelation d G).mulVecLin := by
      rw [initialFullStack_kernel d z hz]
      exact LinearMap.mem_ker.mpr hzero
    obtain ⟨w,hw⟩ := hm
    change (initialRelation d G).mulVec w=v0 at hw
    have hw0 : w=0 := by
      funext i
      have hi := congrFun hw (2,.inl i.castSucc)
      rw [initialRelation_degreeTwo_mulVec] at hi
      simpa [v0] using hi
    have hv0 : v0=0 := by
      rw [hw0,Matrix.mulVec_zero] at hw
      exact hw.symm
    funext i
    have hi := congrFun hv0 (0,i)
    simpa [v0] using hi

end InitialColumnRanks

section ColumnwiseTransfer
open Matrix
open scoped BigOperators

/-- Left multiplication by one actual matrix on every column. -/
def columnLift {R I J F : Type} [Zero R] [DecidableEq F]
    (A : Matrix I J R) : Matrix (I × F) (J × F) R :=
  fun i j => if i.2=j.2 then A i.1 j.1 else 0

theorem columnLift_mulVec_apply {R I J F : Type} [Semiring R]
    [Fintype J] [Fintype F] [DecidableEq F]
    (A : Matrix I J R) (v : J × F → R) (i : I) (f : F) :
    (columnLift (F:=F) A).mulVec v (i,f) =
      A.mulVec (fun j => v (j,f)) i := by
  simp [columnLift,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul]

/-- Actual columnwise kernel/image equality in the original transfer. -/
theorem columnLift_range_eq_ker {I N D F : Type}
    [Fintype N] [Fintype D] [Fintype F] [DecidableEq F]
    (W : Matrix I N ℂ) (K : Matrix N D ℂ)
    (hK : LinearMap.range K.mulVecLin = LinearMap.ker W.mulVecLin) :
    LinearMap.range (columnLift (F:=F) K).mulVecLin =
      LinearMap.ker (columnLift (F:=F) W).mulVecLin := by
  classical
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext a
    rcases a with ⟨i,f⟩
    change (columnLift (F:=F) W).mulVec
      ((columnLift (F:=F) K).mulVec u) (i,f)=0
    rw [columnLift_mulVec_apply]
    have hv : (fun n => (columnLift (F:=F) K).mulVec u (n,f)) =
        K.mulVec (fun d => u (d,f)) := by
      funext n
      exact columnLift_mulVec_apply K u n f
    rw [hv]
    have hm : K.mulVec (fun d => u (d,f)) ∈ LinearMap.ker W.mulVecLin := by
      rw [← hK]
      exact ⟨fun d => u (d,f),rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hm) i
  · intro hv
    have hv0 : (columnLift (F:=F) W).mulVec v=0 :=
      LinearMap.mem_ker.mp hv
    have hex (f : F) : ∃ u : D → ℂ, K.mulVec u = fun n => v (n,f) := by
      have hm : (fun n => v (n,f)) ∈ LinearMap.ker W.mulVecLin := by
        apply LinearMap.mem_ker.mpr
        funext i
        change W.mulVec (fun n => v (n,f)) i=0
        have hh := congrFun hv0 (i,f)
        rwa [columnLift_mulVec_apply] at hh
      rw [← hK] at hm
      exact hm
    choose u hu using hex
    refine ⟨fun a => u a.2 a.1,?_⟩
    funext a
    rcases a with ⟨n,f⟩
    change (columnLift (F:=F) K).mulVec
      (fun a => u a.2 a.1) (n,f)=v (n,f)
    rw [columnLift_mulVec_apply]
    exact congrFun (hu f) n

/-- The relation variables in all columns are independent when the
original relation matrix has full column rank. -/
theorem columnLift_rank_of_full_width {I J F : Type}
    [Fintype I] [Fintype J] [Fintype F] [DecidableEq F]
    (A : Matrix I J ℂ) (hA : A.rank=Fintype.card J) :
    (columnLift (F:=F) A).rank=Fintype.card J*Fintype.card F := by
  classical
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank+finrank ℂ (LinearMap.ker A.mulVecLin)=
    finrank ℂ (J → ℂ) at hd
  rw [hA,Module.finrank_fintype_fun_eq_card] at hd
  have hk : (⊥ : Submodule ℂ (J → ℂ)) = LinearMap.ker A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq bot_le
    rw [finrank_bot]
    omega
  rw [← Fintype.card_prod]
  apply rank_eq_width_of_column_independent
  intro v hv
  have hzero : (columnLift (F:=F) A).mulVec v=0 := funext hv
  funext a
  rcases a with ⟨j,f⟩
  have hm : (fun j => v (j,f)) ∈ LinearMap.ker A.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext i
    change A.mulVec (fun j => v (j,f)) i=0
    have hh := congrFun hzero (i,f)
    rwa [columnLift_mulVec_apply] at hh
  rw [← hk] at hm
  have hzero' : (fun j : J => v (j,f)) = 0 := by simpa using hm
  exact congrFun hzero' j

/-- The actual augmented coefficient matrix of the original proof. -/
def augmentedColumns {R I X Y : Type}
    (B : Matrix I X R) (K : Matrix I Y R) : Matrix I (X ⊕ Y) R :=
  fun i => Sum.elim (B i) (K i)

theorem augmentedColumns_mulVec {R I X Y : Type} [Semiring R]
    [Fintype X] [Fintype Y] (B : Matrix I X R) (K : Matrix I Y R)
    (v : X ⊕ Y → R) :
    (augmentedColumns B K).mulVec v =
      B.mulVec (fun x => v (.inl x)) + K.mulVec (fun y => v (.inr y)) := by
  funext i
  simp [augmentedColumns,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem augmentedColumns_range {I X Y : Type}
    [Fintype X] [Fintype Y] (B : Matrix I X ℂ) (K : Matrix I Y ℂ) :
    LinearMap.range (augmentedColumns B K).mulVecLin =
      LinearMap.range B.mulVecLin ⊔ LinearMap.range K.mulVecLin := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨B.mulVec (fun x => u (.inl x)),⟨_,rfl⟩,
        K.mulVec (fun y => u (.inr y)),⟨_,rfl⟩,
        (augmentedColumns_mulVec B K u).symm⟩
  · intro hv
    obtain ⟨a,⟨u,hu⟩,b,⟨w,hw⟩,he⟩ := Submodule.mem_sup.mp hv
    refine ⟨Sum.elim u w,?_⟩
    change (augmentedColumns B K).mulVec (Sum.elim u w)=v
    rw [augmentedColumns_mulVec]
    change B.mulVec u + K.mulVec w=v
    change B.mulVec u=a at hu
    change K.mulVec w=b at hw
    rw [hu,hw,he]

theorem augmented_column_rank {I N D F X : Type}
    [Fintype N] [Fintype D] [Fintype F] [Fintype X]
    [DecidableEq F]
    (W : Matrix I N ℂ) (K : Matrix N D ℂ)
    (B : Matrix (N × F) X ℂ)
    (hK : LinearMap.range K.mulVecLin = LinearMap.ker W.mulVecLin) :
    (augmentedColumns B (columnLift (F:=F) K)).rank =
      (columnLift (F:=F) W * B).rank + (columnLift (F:=F) K).rank := by
  have h := augmented_composition_rank
    (columnLift (F:=F) W).mulVecLin B.mulVecLin
    (columnLift (F:=F) K).mulVecLin (columnLift_range_eq_ker W K hK)
  rw [LinearMap.range_coprod,← augmentedColumns_range,← Matrix.mulVecLin_mul] at h
  exact h

end ColumnwiseTransfer

section PolynomialSpecialization
open Matrix
open scoped BigOperators
variable {R S : Type} [CommRing R] [CommRing S]

/-- Cofactor construction commutes with specialization, including
singular parameter values. The adjugate is essential here. -/
theorem cofactorRows_map {N D M : Type}
    [Fintype N] [Fintype D] [DecidableEq D]
    (f : R →+* S) (K : Matrix N D R) (J : Matrix D N R)
    (A : Matrix M N R) :
    (cofactorRows K J A).map f =
      cofactorRows (K.map f) (J.map f) (A.map f) := by
  have hd : f (J*K).det=(J.map f*K.map f).det := by
    rw [RingHom.map_det]
    change ((J*K).map f).det=_
    rw [Matrix.map_mul]
  have ha : (J*K).adjugate.map f=(J.map f*K.map f).adjugate := by
    change f.mapMatrix (J*K).adjugate=_
    rw [RingHom.map_adjugate]
    change ((J*K).map f).adjugate=_
    rw [Matrix.map_mul]
  have hm : (A*K*(J*K).adjugate*J).map f =
      A.map f*K.map f*(J.map f*K.map f).adjugate*J.map f := by
    simp only [Matrix.map_mul,ha]
  ext i j
  have hh := congrArg (fun B : Matrix M N S => B i j) hm
  change f ((A*K*(J*K).adjugate*J) i j)=_ at hh
  simp only [Matrix.map_apply,cofactorRows,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,map_sub,map_mul,hd,hh]

theorem evaluateThree_map {N D : Type} (f : R →+* S) (z : R)
    (K : Matrix (Fin 3 × N) D R) :
    (evaluateThree z K).map f=evaluateThree (f z) (K.map f) := by
  ext i j
  simp [evaluateThree,Matrix.map_apply,map_sum,map_mul,map_pow]

theorem structuredCofactorU_map {I N D : Type}
    [Fintype N] [Fintype D] [DecidableEq D]
    (f : R →+* S) (z : I → R)
    (K : Matrix (Fin 3 × N) D R) (J : Matrix D N R)
    (A : Matrix I N R) :
    (structuredCofactorU z K J A).map f =
      structuredCofactorU (fun i => f (z i)) (K.map f) (J.map f) (A.map f) := by
  ext i j
  have h := cofactorRows_map f (evaluateThree (z i) K) J
    (fun (_ : Unit) k => A i k)
  rw [evaluateThree_map] at h
  exact congrArg (fun B : Matrix Unit N S => B () j) h

theorem structuredStack_map {I N : Type}
    (f : R →+* S) (z : I → R) (U : Matrix I N R) :
    (structuredStack z U).map f =
      structuredStack (fun i => f (z i)) (U.map f) := by
  ext i j
  simp [structuredStack,Matrix.map_apply,map_pow,map_mul]

theorem columnLift_map {I J F : Type} [DecidableEq F]
    (f : R →+* S) (A : Matrix I J R) :
    (columnLift (F:=F) A).map f=columnLift (F:=F) (A.map f) := by
  ext i j
  by_cases h : i.2=j.2 <;> simp [columnLift,Matrix.map_apply,h]

theorem augmentedColumns_map {I X Y : Type}
    (f : R →+* S) (B : Matrix I X R) (K : Matrix I Y R) :
    (augmentedColumns B K).map f=augmentedColumns (B.map f) (K.map f) := by
  ext i j
  cases j <;> rfl

end PolynomialSpecialization

section StructuredTransfer
open Matrix MvPolynomial
open scoped BigOperators

/-- All four rank conditions of the original finite-cofactor proof
on one polynomial parameter space. The fixed matrix B is the stacked
input map; the hypothesis is the rank of the original free augmented
witness. The output uses the SAME fixed nodes and a single U.
No independent entries of W or K are assumed. -/
theorem structured_transfer_of_augmented_witness
    (d : ℕ) {G F X : Type} [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Fintype X]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) (hz : Function.Injective z)
    (B : Matrix ((Fin 3 × (Fin (d+1) ⊕ G)) × F) X ℂ)
    (Kstar : Matrix (Fin 3 × (Fin (d+1) ⊕ G)) (Fin d) ℂ)
    (r : ℕ)
    (hstar : r+d*Fintype.card F ≤
      (augmentedColumns B (columnLift (F:=F) Kstar)).rank) :
    ∃ U : Matrix (Fin (2*d+3) ⊕ (G × Fin 3)) (Fin (d+1) ⊕ G) ℂ,
      U.rank=d+1+Fintype.card G ∧
      (structuredStack z U).rank=2*d+3+3*Fintype.card G ∧
      r≤(columnLift (F:=F) (structuredStack z U)*B).rank := by
  classical
  let N := Fin (d+1) ⊕ G
  let P := (Fin 3 × N) × Fin d
  let Kp : Matrix (Fin 3 × N) (Fin d) (MvPolynomial P ℂ) :=
    fun a j => MvPolynomial.X (a,j)
  let J := initialSelector d G
  let S := initialFullU d z
  let c : ℂ →+* MvPolynomial P ℂ := MvPolynomial.C
  let Up := structuredCofactorU (fun i => c (z i)) Kp (J.map c) (S.map c)
  let Wp := structuredStack (fun i => c (z i)) Up
  let Cp := augmentedColumns (B.map c) (columnLift (F:=F) Kp)
  let K (x : P → ℂ) : Matrix (Fin 3 × N) (Fin d) ℂ := fun a j => x (a,j)
  let U (x : P → ℂ) := structuredCofactorU z (K x) J S
  let W (x : P → ℂ) := structuredStack z (U x)
  let A (x : P → ℂ) := augmentedColumns B (columnLift (F:=F) (K x))
  have const_eval {M L : Type} (M₀ : Matrix M L ℂ) (x : P → ℂ) :
      (M₀.map c).map (eval x)=M₀ := by
    ext i j
    simp [c,Matrix.map_apply]
  have sk (x : P → ℂ) : Kp.map (eval x)=K x := by
    ext i j
    change eval x (MvPolynomial.X (i,j)) = x (i,j)
    simp
  have su (x : P → ℂ) : Up.map (eval x)=U x := by
    dsimp only [Up,U]
    rw [structuredCofactorU_map,sk,const_eval,const_eval]
    simp [c]
  have sw (x : P → ℂ) : Wp.map (eval x)=W x := by
    dsimp only [Wp,W]
    rw [structuredStack_map,su]
    simp [c]
  have sa (x : P → ℂ) : Cp.map (eval x)=A x := by
    dsimp only [Cp,A]
    rw [augmentedColumns_map,columnLift_map,sk,const_eval]
  let x₀ : P → ℂ := fun p => initialRelation d G p.1 p.2
  let xstar : P → ℂ := fun p => Kstar p.1 p.2
  have hk₀ : K x₀=initialRelation d G := rfl
  have hu₀ : U x₀=S := by
    dsimp only [U]
    rw [hk₀]
    exact initialFullCofactor_at_witness d z
  have hw₀ : W x₀=structuredStack z S := by
    dsimp only [W]
    rw [hu₀]
  have ha₀ : A xstar=augmentedColumns B (columnLift (F:=F) Kstar) := rfl
  obtain ⟨qK,hqK,hK⟩ := GenericRankOpen.rank_bound_polynomial Kp x₀
  obtain ⟨qU,hqU,hU⟩ := GenericRankOpen.rank_bound_polynomial Up x₀
  obtain ⟨qW,hqW,hW⟩ := GenericRankOpen.rank_bound_polynomial Wp x₀
  obtain ⟨qA,hqA,hA⟩ := GenericRankOpen.rank_bound_polynomial Cp xstar
  let Q := qK*qU*qW*qA
  have hQ : Q≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqK hqU) hqW) hqA
  have hex : ∃ x : P → ℂ, eval x Q≠0 := by
    by_contra! h
    apply hQ
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  change eval x (qK*qU*qW*qA)≠0 at hx
  rw [map_mul,map_mul,map_mul] at hx
  have hq₁ := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
    (mul_ne_zero_iff.mp hx).1).1).1
  have hq₂ := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
    (mul_ne_zero_iff.mp hx).1).1).2
  have hq₃ := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2
  have hq₄ := (mul_ne_zero_iff.mp hx).2
  have hk := hK x hq₁
  rw [sk,sk,hk₀,initialRelation_rank] at hk
  have hu := hU x hq₂
  rw [su,su,hu₀] at hu
  change (initialFullU d z).rank≤(U x).rank at hu
  rw [initialFullU_rank d z hz] at hu
  have hw := hW x hq₃
  rw [sw,sw,hw₀] at hw
  change (structuredStack z (initialFullU d z)).rank≤(W x).rank at hw
  rw [initialFullStack_rank d z hz] at hw
  have ha := hA x hq₄
  rw [sa,sa,ha₀] at ha
  have hkfull : (K x).rank=d := by
    have h := Matrix.rank_le_card_width (K x)
    simp only [Fintype.card_fin] at h
    omega
  have hufull : (U x).rank=d+1+Fintype.card G := by
    have h := Matrix.rank_le_card_width (U x)
    change (U x).rank≤Fintype.card (Fin (d+1) ⊕ G) at h
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  have hwfull : (W x).rank=2*d+3+3*Fintype.card G := by
    have h := Matrix.rank_le_card_height (W x)
    change (W x).rank≤Fintype.card (Fin (2*d+3) ⊕ (G × Fin 3)) at h
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
    omega
  have hzero : W x*K x=0 := structuredCofactor_annihilates z (K x) J S
  have hker : LinearMap.range (K x).mulVecLin=LinearMap.ker (W x).mulVecLin := by
    apply range_eq_ker_of_rank_sum _ _ hzero
    rw [hkfull,hwfull]
    change 2*d+3+3*Fintype.card G+d=Fintype.card (Fin 3 × (Fin (d+1) ⊕ G))
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    omega
  have haug := augmented_column_rank (W x) (K x) B hker
  have hcol := columnLift_rank_of_full_width (F:=F) (K x)
    (by simpa only [Fintype.card_fin] using hkfull)
  rw [Fintype.card_fin] at hcol
  rw [hcol] at haug
  -- The original free-witness lower bound is transported by ha.
  have hb : r+d*Fintype.card F≤(A x).rank := hstar.trans ha
  change (A x).rank=(columnLift (F:=F) (W x)*B).rank+d*Fintype.card F at haug
  refine ⟨U x,hufull,hwfull,?_⟩
  change r≤(columnLift (F:=F) (W x)*B).rank
  omega

/-- Apply the preceding theorem to the actual free witness and its
kernel basis, as in the original augmented-image argument. -/
theorem structured_transfer_of_free_witness
    (d : ℕ) {G F X : Type} [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Fintype X]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) (hz : Function.Injective z)
    (B : Matrix ((Fin 3 × (Fin (d+1) ⊕ G)) × F) X ℂ)
    (Wstar : Matrix (Fin (2*d+3) ⊕ (G × Fin 3)) (Fin 3 × (Fin (d+1) ⊕ G)) ℂ)
    (Kstar : Matrix (Fin 3 × (Fin (d+1) ⊕ G)) (Fin d) ℂ)
    (hker : LinearMap.range Kstar.mulVecLin=LinearMap.ker Wstar.mulVecLin)
    (hk : Kstar.rank=d) (r : ℕ)
    (hr : r≤(columnLift (F:=F) Wstar*B).rank) :
    ∃ U : Matrix (Fin (2*d+3) ⊕ (G × Fin 3)) (Fin (d+1) ⊕ G) ℂ,
      U.rank=d+1+Fintype.card G ∧
      (structuredStack z U).rank=2*d+3+3*Fintype.card G ∧
      r≤(columnLift (F:=F) (structuredStack z U)*B).rank := by
  apply structured_transfer_of_augmented_witness d z hz B Kstar r
  have ha := augmented_column_rank Wstar Kstar B hker
  have hcol := columnLift_rank_of_full_width (F:=F) Kstar
    (by simpa only [Fintype.card_fin] using hk)
  rw [Fintype.card_fin] at hcol
  rw [ha,hcol]
  omega

end StructuredTransfer

section FreeWitnessPreparation
open Matrix MvPolynomial
open scoped BigOperators

/-- The given free witness need not have full row rank. The original
common-open argument supplies a free witness that does, preserving
the lower bound after the fixed input map. -/
theorem full_row_free_witness {I J F X : Type}
    [Fintype I] [Fintype J] [Fintype F] [DecidableEq F] [Fintype X]
    (B : Matrix (J × F) X ℂ) (W₀ Wstar : Matrix I J ℂ)
    (h₀ : W₀.rank=Fintype.card I)
    (r : ℕ) (hr : r≤(columnLift (F:=F) Wstar*B).rank) :
    ∃ W : Matrix I J ℂ, W.rank=Fintype.card I ∧
      r≤(columnLift (F:=F) W*B).rank := by
  classical
  let P := I × J
  let V : Matrix I J (MvPolynomial P ℂ) := fun i j => MvPolynomial.X (i,j)
  let Cmat := columnLift (F:=F) V * B.map (C : ℂ →+* MvPolynomial P ℂ)
  let x₀ : P → ℂ := fun a => W₀ a.1 a.2
  let xstar : P → ℂ := fun a => Wstar a.1 a.2
  let W (x : P → ℂ) : Matrix I J ℂ := fun i j => x (i,j)
  have sv (x : P → ℂ) : V.map (eval x)=W x := by
    ext i j
    change eval x (MvPolynomial.X (i,j)) = x (i,j)
    simp
  have sc (x : P → ℂ) : Cmat.map (eval x)=columnLift (F:=F) (W x)*B := by
    dsimp only [Cmat]
    rw [Matrix.map_mul,columnLift_map,sv]
    have hb : (B.map (C : ℂ →+* MvPolynomial P ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [hb]
  have hw₀ : W x₀=W₀ := rfl
  have hwstar : W xstar=Wstar := rfl
  obtain ⟨q₁,hq₁,h₁⟩ := GenericRankOpen.rank_bound_polynomial V x₀
  obtain ⟨q₂,hq₂,h₂⟩ := GenericRankOpen.rank_bound_polynomial Cmat xstar
  have hq : q₁*q₂≠0 := mul_ne_zero hq₁ hq₂
  have hex : ∃ x : P → ℂ, eval x (q₁*q₂)≠0 := by
    by_contra! h
    apply hq
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  rw [map_mul] at hx
  have hW := h₁ x (mul_ne_zero_iff.mp hx).1
  rw [sv,sv,hw₀,h₀] at hW
  have hc := h₂ x (mul_ne_zero_iff.mp hx).2
  rw [sc,sc,hwstar] at hc
  exact ⟨W x,le_antisymm (Matrix.rank_le_card_height _) hW,hr.trans hc⟩

/-- The relation matrix is obtained from an actual basis of ker W;
it is not an assumed auxiliary witness. -/
theorem relation_matrix_of_kernel {I J : Type} [Fintype J]
    (W : Matrix I J ℂ) (d : ℕ)
    (hd : finrank ℂ (LinearMap.ker W.mulVecLin)=d) :
    ∃ K : Matrix J (Fin d) ℂ, K.rank=d ∧
      LinearMap.range K.mulVecLin=LinearMap.ker W.mulVecLin := by
  classical
  let R := LinearMap.ker W.mulVecLin
  let e : (Fin d → ℂ) ≃ₗ[ℂ] R :=
    ((Module.finBasis ℂ R).reindex (finCongr hd)).equivFun.symm
  let L : (Fin d → ℂ) →ₗ[ℂ] (J → ℂ) := R.subtype.comp e.toLinearMap
  let K := LinearMap.toMatrix' L
  have hL : K.mulVecLin=L := by
    apply LinearMap.ext
    intro v
    change (LinearMap.toMatrix' L).mulVec v=L v
    rw [LinearMap.toMatrix'_mulVec]
  have hk : LinearMap.range K.mulVecLin=R := by
    rw [hL]
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      exact (e u).property
    · intro hv
      refine ⟨e.symm ⟨v,hv⟩,?_⟩
      change (e (e.symm ⟨v,hv⟩)).val=v
      rw [e.apply_symm_apply]
  refine ⟨K,?_,hk⟩
  change finrank ℂ (LinearMap.range K.mulVecLin)=d
  rw [hk]
  exact hd

/-- Original one-sided finite cofactor transfer, with no assumption
that the free witness is full row rank and no supplied relation basis.
All rank conditions use the same fixed node tuple. This proves the
transfer part of canonical §2.1, not the independent free rank bound. -/
theorem structured_transfer_from_any_free_witness
    (d : ℕ) {G F X : Type} [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Fintype X]
    (z : Fin (2*d+3) ⊕ (G × Fin 3) → ℂ) (hz : Function.Injective z)
    (B : Matrix ((Fin 3 × (Fin (d+1) ⊕ G)) × F) X ℂ)
    (Wstar : Matrix (Fin (2*d+3) ⊕ (G × Fin 3)) (Fin 3 × (Fin (d+1) ⊕ G)) ℂ)
    (r : ℕ) (hr : r≤(columnLift (F:=F) Wstar*B).rank) :
    ∃ U : Matrix (Fin (2*d+3) ⊕ (G × Fin 3)) (Fin (d+1) ⊕ G) ℂ,
      U.rank=d+1+Fintype.card G ∧
      (structuredStack z U).rank=2*d+3+3*Fintype.card G ∧
      r≤(columnLift (F:=F) (structuredStack z U)*B).rank := by
  classical
  have h₀ : (structuredStack z (initialFullU d z)).rank=
      Fintype.card (Fin (2*d+3) ⊕ (G × Fin 3)) := by
    rw [initialFullStack_rank d z hz]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨W,hW,hR⟩ := full_row_free_witness B _ Wstar h₀ r hr
  have hdim := W.mulVecLin.finrank_range_add_finrank_ker
  change W.rank+finrank ℂ (LinearMap.ker W.mulVecLin)=
    finrank ℂ (Fin 3 × (Fin (d+1) ⊕ G) → ℂ) at hdim
  rw [hW,Module.finrank_fintype_fun_eq_card] at hdim
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hdim
  have hd : finrank ℂ (LinearMap.ker W.mulVecLin)=d := by omega
  obtain ⟨K,hK,hker⟩ := relation_matrix_of_kernel W d hd
  exact structured_transfer_of_free_witness d z hz B W K hker hK r hR

end FreeWitnessPreparation

section FreeKroneckerReflection
open Matrix
open scoped BigOperators

/-- Fixed-map reflection identity for actual coefficient matrices.
The two complementary kernel/image identities are the only
hypotheses; there is no generic rank assumption here. -/
theorem matrix_rank_reflection {E I J H D : Type}
    [Fintype E] [Fintype H] [Fintype D]
    (A : Matrix I E ℂ) (B : Matrix E H ℂ)
    (C : Matrix J E ℂ) (K : Matrix E D ℂ)
    (hB : LinearMap.range B.mulVecLin = LinearMap.ker C.mulVecLin)
    (hK : LinearMap.range K.mulVecLin = LinearMap.ker A.mulVecLin) :
    (A*B).rank+K.rank = B.rank+(C*K).rank := by
  have h₁ := augmented_composition_rank A.mulVecLin B.mulVecLin K.mulVecLin hK
  have h₂ := augmented_composition_rank C.mulVecLin K.mulVecLin B.mulVecLin hB
  rw [LinearMap.range_coprod,← Matrix.mulVecLin_mul] at h₁ h₂
  rw [sup_comm] at h₂
  change finrank ℂ ↥(LinearMap.range B.mulVecLin ⊔
    LinearMap.range K.mulVecLin)=(A*B).rank+K.rank at h₁
  change finrank ℂ ↥(LinearMap.range B.mulVecLin ⊔
    LinearMap.range K.mulVecLin)=(C*K).rank+B.rank at h₂
  omega

/-- Stack the same right factor along the untouched left index.
The middle indices are (summand, left, right). -/
def inputStack {R T N F H : Type} [Zero R] [DecidableEq N]
    (P : Matrix (T × F) H R) :
    Matrix ((T × N) × F) (N × H) R :=
  fun i j => if i.1.2=j.1 then P (i.1.1,i.2) j.2 else 0

/-- Stack the quotient on the untouched left index, in the same
middle coordinates as inputStack. -/
def quotientStack {R T N F E : Type} [Zero R] [DecidableEq N]
    (Q : Matrix E (T × F) R) :
    Matrix (N × E) ((T × N) × F) R :=
  fun i j => if i.1=j.1.2 then Q i.2 (j.1.1,j.2) else 0

/-- Literal sum of products of the original two families. -/
def freeKronecker {R T N F H I : Type} [Semiring R] [Fintype T]
    (W : Matrix I (T × N) R) (P : Matrix (T × F) H R) :
    Matrix (I × F) (N × H) R :=
  fun i j => ∑ t : T, W i.1 (t,j.1)*P (t,i.2) j.2

/-- The original free Kronecker sum factors through precisely
the stacked input and concatenated output maps. -/
theorem freeKronecker_factor {R T N F H I : Type}
    [CommSemiring R] [Fintype T] [Fintype N] [Fintype F]
    [DecidableEq N] [DecidableEq F]
    (W : Matrix I (T × N) R) (P : Matrix (T × F) H R) :
    columnLift (F:=F) W * inputStack (N:=N) P = freeKronecker W P := by
  ext i j
  rcases i with ⟨i,f⟩
  rcases j with ⟨n,h⟩
  simp [Matrix.mul_apply,columnLift,inputStack,freeKronecker,
    Fintype.sum_prod_type,ite_mul,mul_ite]

/-- The reflected Kronecker sum uses the actual kernel coefficients
K and quotient coefficients Q, not a matrix with independent
entries substituted after the reflection. -/
def reflectedKronecker {R T N F D E : Type} [Semiring R] [Fintype T]
    (K : Matrix (T × N) D R) (Q : Matrix E (T × F) R) :
    Matrix (N × E) (D × F) R :=
  fun i j => ∑ t : T, K (t,i.1) j.1*Q i.2 (t,j.2)

theorem reflectedKronecker_factor {R T N F D E : Type}
    [CommSemiring R] [Fintype T] [Fintype N] [Fintype F]
    [DecidableEq N] [DecidableEq F]
    (K : Matrix (T × N) D R) (Q : Matrix E (T × F) R) :
    quotientStack (N:=N) Q * columnLift (F:=F) K =
      reflectedKronecker K Q := by
  ext i j
  rcases i with ⟨n,e⟩
  rcases j with ⟨d,f⟩
  simp [Matrix.mul_apply,quotientStack,columnLift,reflectedKronecker,
    Fintype.sum_prod_type,ite_mul,mul_ite,mul_comm]

/-- The input stack acts on each left coordinate independently. -/
theorem inputStack_mulVec_apply {R T N F H : Type}
    [Semiring R] [Fintype N] [Fintype H] [DecidableEq N]
    (P : Matrix (T × F) H R) (v : N × H → R)
    (t : T) (n : N) (f : F) :
    (inputStack (N:=N) P).mulVec v ((t,n),f) =
      P.mulVec (fun h => v (n,h)) (t,f) := by
  simp [Matrix.mulVec,dotProduct,inputStack,Fintype.sum_prod_type,ite_mul]

/-- The quotient stack acts on each left coordinate independently. -/
theorem quotientStack_mulVec_apply {R T N F E : Type}
    [Semiring R] [Fintype T] [Fintype N] [Fintype F] [DecidableEq N]
    (Q : Matrix E (T × F) R) (v : (T × N) × F → R)
    (n : N) (e : E) :
    (quotientStack (N:=N) Q).mulVec v (n,e) =
      Q.mulVec (fun a => v ((a.1,n),a.2)) e := by
  simp [Matrix.mulVec,dotProduct,quotientStack,Fintype.sum_prod_type,ite_mul]

/-- The actual quotient kernel is precisely the image of the input
stack whenever the original right factor is a basis of ker Q. -/
theorem inputStack_range_eq_ker {T N F H E : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype H] [DecidableEq N]
    (P : Matrix (T × F) H ℂ) (Q : Matrix E (T × F) ℂ)
    (hP : LinearMap.range P.mulVecLin = LinearMap.ker Q.mulVecLin) :
    LinearMap.range (inputStack (N:=N) P).mulVecLin =
      LinearMap.ker (quotientStack (N:=N) Q).mulVecLin := by
  classical
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext a
    rcases a with ⟨n,e⟩
    change (quotientStack (N:=N) Q).mulVec
      ((inputStack (N:=N) P).mulVec u) (n,e)=0
    rw [quotientStack_mulVec_apply]
    have he : (fun a : T × F => (inputStack (N:=N) P).mulVec u ((a.1,n),a.2)) =
        P.mulVec (fun h => u (n,h)) := by
      funext a
      exact inputStack_mulVec_apply P u a.1 n a.2
    rw [he]
    have hm : P.mulVec (fun h => u (n,h)) ∈ LinearMap.ker Q.mulVecLin := by
      rw [← hP]
      exact ⟨_,rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hm) e
  · intro hv
    have hv₀ : (quotientStack (N:=N) Q).mulVec v=0 := LinearMap.mem_ker.mp hv
    have hex (n : N) : ∃ u : H → ℂ,
        P.mulVec u=fun a => v ((a.1,n),a.2) := by
      have hm : (fun a : T × F => v ((a.1,n),a.2)) ∈ LinearMap.ker Q.mulVecLin := by
        apply LinearMap.mem_ker.mpr
        funext e
        change Q.mulVec (fun a => v ((a.1,n),a.2)) e=0
        have hh := congrFun hv₀ (n,e)
        rwa [quotientStack_mulVec_apply] at hh
      rw [← hP] at hm
      exact hm
    choose u hu using hex
    refine ⟨fun a => u a.1 a.2,?_⟩
    funext a
    rcases a with ⟨⟨t,n⟩,f⟩
    change (inputStack (N:=N) P).mulVec (fun a => u a.1 a.2) ((t,n),f) =
      v ((t,n),f)
    rw [inputStack_mulVec_apply]
    exact congrFun (hu n) (t,f)

/-- The fixed-matrix form of the paper's free castling identity.
No genericity has been invoked at this stage. -/
theorem freeKronecker_rank_reflection {T N F H I D E : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype H] [Fintype D]
    [DecidableEq N] [DecidableEq F]
    (W : Matrix I (T × N) ℂ) (P : Matrix (T × F) H ℂ)
    (K : Matrix (T × N) D ℂ) (Q : Matrix E (T × F) ℂ)
    (hK : LinearMap.range K.mulVecLin = LinearMap.ker W.mulVecLin)
    (hP : LinearMap.range P.mulVecLin = LinearMap.ker Q.mulVecLin) :
    (freeKronecker W P).rank + (columnLift (F:=F) K).rank =
      (inputStack (N:=N) P).rank + (reflectedKronecker K Q).rank := by
  have h := matrix_rank_reflection
    (columnLift (F:=F) W) (inputStack (N:=N) P)
    (quotientStack (N:=N) Q) (columnLift (F:=F) K)
    (inputStack_range_eq_ker P Q hP) (columnLift_range_eq_ker W K hK)
  rw [freeKronecker_factor,reflectedKronecker_factor] at h
  exact h

end FreeKroneckerReflection

section FreeReflectionRanks
open Matrix
open scoped BigOperators

/-- The full-width right factor supplies exactly N*H independent
columns of the actual stacked input matrix. -/
theorem inputStack_rank_of_full_width {T N F H : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype H] [DecidableEq N]
    (P : Matrix (T × F) H ℂ) (hP : P.rank=Fintype.card H) :
    (inputStack (N:=N) P).rank=Fintype.card N*Fintype.card H := by
  classical
  have hd := P.mulVecLin.finrank_range_add_finrank_ker
  change P.rank+finrank ℂ (LinearMap.ker P.mulVecLin)=
    finrank ℂ (H → ℂ) at hd
  rw [hP,Module.finrank_fintype_fun_eq_card] at hd
  have hk : (⊥ : Submodule ℂ (H → ℂ)) = LinearMap.ker P.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq bot_le
    rw [finrank_bot]
    omega
  rw [← Fintype.card_prod]
  apply rank_eq_width_of_column_independent
  intro v hv
  have hv₀ : (inputStack (N:=N) P).mulVec v=0 := funext hv
  funext a
  rcases a with ⟨n,h⟩
  have hm : (fun h => v (n,h)) ∈ LinearMap.ker P.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext a
    change P.mulVec (fun h => v (n,h)) a=0
    have hh := congrFun hv₀ ((a.1,n),a.2)
    rwa [inputStack_mulVec_apply] at hh
  rw [← hk] at hm
  have hzero' : (fun h : H => v (n,h)) = 0 := by simpa using hm
  exact congrFun hzero' h

/-- Exact numerical form of the fixed castling identity in §2(b).
K and P are full-column-rank bases of the respective kernels. -/
theorem freeKronecker_rank_reflection_full {T N F H I D E : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype H] [Fintype D]
    [DecidableEq N] [DecidableEq F]
    (W : Matrix I (T × N) ℂ) (P : Matrix (T × F) H ℂ)
    (K : Matrix (T × N) D ℂ) (Q : Matrix E (T × F) ℂ)
    (hK : LinearMap.range K.mulVecLin = LinearMap.ker W.mulVecLin)
    (hP : LinearMap.range P.mulVecLin = LinearMap.ker Q.mulVecLin)
    (hKd : K.rank=Fintype.card D) (hPh : P.rank=Fintype.card H) :
    (freeKronecker W P).rank + Fintype.card D*Fintype.card F =
      Fintype.card N*Fintype.card H + (reflectedKronecker K Q).rank := by
  have h := freeKronecker_rank_reflection W P K Q hK hP
  rw [columnLift_rank_of_full_width K hKd,
    inputStack_rank_of_full_width P hPh] at h
  exact h

/-- If the reflected matrix attains its smaller outer cut, then
the actual original free matrix attains its smaller outer cut.
This is a rank transfer, not an assumption that the reflected
rank bound is already proved for every shape. -/
theorem freeKronecker_full_of_reflected_full {T N F H I D E : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype H] [Fintype I]
    [Fintype D] [Fintype E] [DecidableEq N] [DecidableEq F]
    (W : Matrix I (T × N) ℂ) (P : Matrix (T × F) H ℂ)
    (K : Matrix (T × N) D ℂ) (Q : Matrix E (T × F) ℂ)
    (hK : LinearMap.range K.mulVecLin = LinearMap.ker W.mulVecLin)
    (hP : LinearMap.range P.mulVecLin = LinearMap.ker Q.mulVecLin)
    (hKd : K.rank=Fintype.card D) (hPh : P.rank=Fintype.card H)
    (hn : Fintype.card I+Fintype.card D=Fintype.card T*Fintype.card N)
    (hH : Fintype.card H+Fintype.card E=Fintype.card T*Fintype.card F)
    (hr : (reflectedKronecker K Q).rank =
      min (Fintype.card D*Fintype.card F) (Fintype.card N*Fintype.card E)) :
    (freeKronecker W P).rank =
      min (Fintype.card N*Fintype.card H) (Fintype.card I*Fintype.card F) := by
  have he := freeKronecker_rank_reflection_full W P K Q hK hP hKd hPh
  rw [hr] at he
  have hbalance :
      Fintype.card I*Fintype.card F+Fintype.card D*Fintype.card F =
        Fintype.card N*Fintype.card H+Fintype.card N*Fintype.card E := by
    calc
      _ = (Fintype.card I+Fintype.card D)*Fintype.card F := by ring
      _ = Fintype.card N*(Fintype.card H+Fintype.card E) := by
        rw [hn,hH]
        ring
      _ = _ := by ring
  by_cases h : Fintype.card D*Fintype.card F≤Fintype.card N*Fintype.card E
  · rw [min_eq_left h] at he
    rw [min_eq_left (by omega)]
    omega
  · have h' : Fintype.card N*Fintype.card E≤Fintype.card D*Fintype.card F := by omega
    rw [min_eq_right h'] at he
    rw [min_eq_right (by omega)]
    omega

end FreeReflectionRanks

section ReflectionExistence
open Matrix
open scoped BigOperators

/-- A full-column-rank relation matrix has an actual quotient map.
Construct it using a basis of the kernel of the transpose, not
by assuming that the desired complementary matrices exist. -/
theorem quotient_matrix_of_range {J D : Type}
    [Fintype J] [Fintype D]
    (K : Matrix J D ℂ) (n : ℕ)
    (hk : K.rank=Fintype.card D)
    (hn : n+Fintype.card D=Fintype.card J) :
    ∃ W : Matrix (Fin n) J ℂ, W.rank=n ∧
      LinearMap.range K.mulVecLin=LinearMap.ker W.mulVecLin := by
  classical
  have hd := K.transpose.mulVecLin.finrank_range_add_finrank_ker
  change K.transpose.rank+finrank ℂ (LinearMap.ker K.transpose.mulVecLin)=
    finrank ℂ (J → ℂ) at hd
  rw [Matrix.rank_transpose,hk,Module.finrank_fintype_fun_eq_card] at hd
  have hd' : finrank ℂ (LinearMap.ker K.transpose.mulVecLin)=n := by omega
  obtain ⟨L,hL,hker⟩ := relation_matrix_of_kernel K.transpose n hd'
  let W := L.transpose
  have hw : W.rank=n := by
    change L.transpose.rank=n
    rw [Matrix.rank_transpose,hL]
  have hzero : K.transpose*L=0 := by
    ext i j
    have hm : L.mulVec (Pi.single j (1:ℂ)) ∈ LinearMap.ker K.transpose.mulVecLin := by
      rw [← hker]
      exact ⟨_,rfl⟩
    have hh := congrFun (LinearMap.mem_ker.mp hm) i
    change K.transpose.mulVec (L.mulVec (Pi.single j (1:ℂ))) i=0 at hh
    rw [Matrix.mulVec_mulVec] at hh
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using hh
  have hwk : W*K=0 := by
    have h := congrArg (fun A : Matrix D (Fin n) ℂ => A.transpose) hzero
    simpa [W,Matrix.transpose_mul] using h
  refine ⟨W,hw,range_eq_ker_of_rank_sum W K hwk ?_⟩
  rw [hw,hk]
  exact hn

/-- Converse direction of free castling for actual full-rank
reflected factors. Both the original quotient and the original
input factor are constructed from their kernel spaces. -/
theorem exists_free_of_full_reflected {T N F D E : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype D] [Fintype E]
    [DecidableEq N] [DecidableEq F]
    (n H : ℕ)
    (K : Matrix (T × N) D ℂ) (Q : Matrix E (T × F) ℂ)
    (hk : K.rank=Fintype.card D) (hq : Q.rank=Fintype.card E)
    (hn : n+Fintype.card D=Fintype.card T*Fintype.card N)
    (hH : H+Fintype.card E=Fintype.card T*Fintype.card F)
    (hr : (reflectedKronecker K Q).rank =
      min (Fintype.card D*Fintype.card F) (Fintype.card N*Fintype.card E)) :
    ∃ W : Matrix (Fin n) (T × N) ℂ,
      ∃ P : Matrix (T × F) (Fin H) ℂ,
        (freeKronecker W P).rank =
          min (Fintype.card N*H) (n*Fintype.card F) := by
  classical
  obtain ⟨W,_,hw⟩ := quotient_matrix_of_range K n hk
    (by simpa only [Fintype.card_prod] using hn)
  have hd := Q.mulVecLin.finrank_range_add_finrank_ker
  change Q.rank+finrank ℂ (LinearMap.ker Q.mulVecLin)=
    finrank ℂ (T × F → ℂ) at hd
  rw [hq,Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at hd
  have hd' : finrank ℂ (LinearMap.ker Q.mulVecLin)=H := by omega
  obtain ⟨P,hp,hker⟩ := relation_matrix_of_kernel Q H hd'
  refine ⟨W,P,?_⟩
  have h := freeKronecker_full_of_reflected_full W P K Q hw hker hk
    (by simpa only [Fintype.card_fin] using hp)
    (by simpa only [Fintype.card_fin] using hn)
    (by simpa only [Fintype.card_fin] using hH) hr
  simpa only [Fintype.card_fin] using h

/-- The numerical ratio threshold from §2(b). Once the original
ratio is at most w-1/(w-1), the reflected ratio is at most w-1.
Use signed integer arithmetic, so no division or rounding is hidden. -/
theorem reflected_ratio_bound (w N n d : ℤ)
    (hd : d=w*N-n)
    (h : (w-1)*n ≤ (w*(w-1)-1)*N) :
    N ≤ (w-1)*d := by
  rw [hd]
  nlinarith only [h]

/-- The HIGH/LOW fallback inequality in the original proof, derived
uniformly from the strict reflected ratio threshold and w=t+1. -/
theorem secondary_ratio_gt (t x y : ℤ) (ht : 3≤t) (hy : 0<y)
    (h : (t*(t+1)-1)*y < t*x) : 11*y<3*x := by
  have hp : 0 ≤ (t-3)*(3*t+1) := mul_nonneg (by omega) (by omega)
  have hpoly : 0 ≤ 3*(t*(t+1)-1)-11*t := by nlinarith only [hp]
  have hmul := mul_nonneg hpoly (le_of_lt hy)
  have htpos : 0<t := by omega
  by_contra! hbad
  have hmul' := mul_le_mul_of_nonneg_left hbad (le_of_lt htpos)
  have hstrict := mul_lt_mul_of_pos_left h (show (0:ℤ)<3 by norm_num)
  nlinarith only [hmul,hmul',hstrict]

end ReflectionExistence

section ReflectionGenericWitness
open Matrix MvPolynomial
open scoped BigOperators

/-- A full-column-rank coordinate inclusion, for arbitrary finite
index types with the indicated cardinality bound. -/
theorem exists_full_width_matrix {I J : Type} [Fintype I] [Fintype J]
    (h : Fintype.card J≤Fintype.card I) :
    ∃ A : Matrix I J ℂ, A.rank=Fintype.card J := by
  classical
  let e : J → I := fun j => (Fintype.equivFin I).symm
    ⟨(Fintype.equivFin J j).val,(Fintype.equivFin J j).isLt.trans_le h⟩
  have he : Function.Injective e := by
    intro j k hj
    apply (Fintype.equivFin J).injective
    apply Fin.ext
    have hh := (Fintype.equivFin I).symm.injective hj
    exact congrArg (fun i : Fin (Fintype.card I) => i.val) hh
  let A : Matrix I J ℂ := fun i j => if e j=i then 1 else 0
  refine ⟨A,rank_eq_width_of_column_independent A ?_⟩
  intro u hu
  funext j
  have hj := hu (e j)
  simpa [A,he.eq_iff,ite_mul] using hj

theorem exists_full_height_matrix {I J : Type} [Fintype I] [Fintype J]
    (h : Fintype.card I≤Fintype.card J) :
    ∃ A : Matrix I J ℂ, A.rank=Fintype.card I := by
  obtain ⟨A,hA⟩ := exists_full_width_matrix (I:=J) (J:=I) h
  exact ⟨A.transpose,by rw [Matrix.rank_transpose,hA]⟩

/-- Specialization commutes with the literal reflected Kronecker sum. -/
theorem reflectedKronecker_map {R S T N F D E : Type}
    [CommSemiring R] [CommSemiring S] [Fintype T]
    (f : R →+* S) (K : Matrix (T × N) D R) (Q : Matrix E (T × F) R) :
    (reflectedKronecker K Q).map f=reflectedKronecker (K.map f) (Q.map f) := by
  ext i j
  simp [reflectedKronecker,Matrix.map_apply,map_sum,map_mul]

/-- Both reflected factors can be made full rank on the same open
where the reflected Kronecker rank bound holds. The supplied rank
witness can be arbitrary, even singular in either factor. -/
theorem full_reflected_factors {T N F D E : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype D] [Fintype E]
    (hd : Fintype.card D≤Fintype.card T*Fintype.card N)
    (he : Fintype.card E≤Fintype.card T*Fintype.card F)
    (Kstar : Matrix (T × N) D ℂ) (Qstar : Matrix E (T × F) ℂ)
    (r : ℕ) (hr : r≤(reflectedKronecker Kstar Qstar).rank) :
    ∃ K : Matrix (T × N) D ℂ, ∃ Q : Matrix E (T × F) ℂ,
      K.rank=Fintype.card D ∧ Q.rank=Fintype.card E ∧
      r≤(reflectedKronecker K Q).rank := by
  classical
  obtain ⟨K₀,hK₀⟩ := exists_full_width_matrix (I:=T × N) (J:=D)
    (by simpa only [Fintype.card_prod] using hd)
  obtain ⟨Q₀,hQ₀⟩ := exists_full_height_matrix (I:=E) (J:=T × F)
    (by simpa only [Fintype.card_prod] using he)
  let P := ((T × N) × D) ⊕ (E × (T × F))
  let Kp : Matrix (T × N) D (MvPolynomial P ℂ) :=
    fun i j => MvPolynomial.X (.inl (i,j))
  let Qp : Matrix E (T × F) (MvPolynomial P ℂ) :=
    fun i j => MvPolynomial.X (.inr (i,j))
  let Rp := reflectedKronecker Kp Qp
  let K (x : P → ℂ) : Matrix (T × N) D ℂ := fun i j => x (.inl (i,j))
  let Q (x : P → ℂ) : Matrix E (T × F) ℂ := fun i j => x (.inr (i,j))
  let point (A : Matrix (T × N) D ℂ) (B : Matrix E (T × F) ℂ) : P → ℂ :=
    Sum.elim (fun a => A a.1 a.2) (fun a => B a.1 a.2)
  have sk (x : P → ℂ) : Kp.map (eval x)=K x := by
    ext i j
    change eval x (MvPolynomial.X (Sum.inl (i,j))) = x (Sum.inl (i,j))
    simp
  have sq (x : P → ℂ) : Qp.map (eval x)=Q x := by
    ext i j
    change eval x (MvPolynomial.X (Sum.inr (i,j))) = x (Sum.inr (i,j))
    simp
  have sr (x : P → ℂ) : Rp.map (eval x)=reflectedKronecker (K x) (Q x) := by
    dsimp only [Rp]
    rw [reflectedKronecker_map,sk,sq]
  have kpoint (A : Matrix (T × N) D ℂ) (B : Matrix E (T × F) ℂ) :
      K (point A B)=A := rfl
  have qpoint (A : Matrix (T × N) D ℂ) (B : Matrix E (T × F) ℂ) :
      Q (point A B)=B := rfl
  obtain ⟨a,ha,hA⟩ := GenericRankOpen.rank_bound_polynomial Kp (point K₀ Q₀)
  obtain ⟨b,hb,hB⟩ := GenericRankOpen.rank_bound_polynomial Qp (point K₀ Q₀)
  obtain ⟨c,hc,hC⟩ := GenericRankOpen.rank_bound_polynomial Rp (point Kstar Qstar)
  have hprod : a*b*c≠0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hex : ∃ x : P → ℂ, eval x (a*b*c)≠0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  rw [map_mul,map_mul] at hx
  have hk := hA x (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).1
  have hq := hB x (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2
  have hrc := hC x (mul_ne_zero_iff.mp hx).2
  rw [sk,sk,kpoint,hK₀] at hk
  rw [sq,sq,qpoint,hQ₀] at hq
  rw [sr,sr,kpoint,qpoint] at hrc
  exact ⟨K x,Q x,le_antisymm (Matrix.rank_le_card_width _) hk,
    le_antisymm (Matrix.rank_le_card_height _) hq,hr.trans hrc⟩

/-- Existence direction of original free castling, with all generic
full-rank conditions discharged, even for an arbitrary reflected
witness at the smaller outer cut. -/
theorem exists_free_of_reflected {T N F D E : Type}
    [Fintype T] [Fintype N] [Fintype F] [Fintype D] [Fintype E]
    [DecidableEq N] [DecidableEq F]
    (n H : ℕ)
    (hn : n+Fintype.card D=Fintype.card T*Fintype.card N)
    (hH : H+Fintype.card E=Fintype.card T*Fintype.card F)
    (Kstar : Matrix (T × N) D ℂ) (Qstar : Matrix E (T × F) ℂ)
    (hr : min (Fintype.card D*Fintype.card F) (Fintype.card N*Fintype.card E)
      ≤ (reflectedKronecker Kstar Qstar).rank) :
    ∃ W : Matrix (Fin n) (T × N) ℂ, ∃ P : Matrix (T × F) (Fin H) ℂ,
      (freeKronecker W P).rank=min (Fintype.card N*H) (n*Fintype.card F) := by
  obtain ⟨K,Q,hk,hq,hr'⟩ := full_reflected_factors (by omega) (by omega) Kstar Qstar _ hr
  have hcut : (reflectedKronecker K Q).rank≤
      min (Fintype.card D*Fintype.card F) (Fintype.card N*Fintype.card E) := by
    apply le_min
    · simpa only [Fintype.card_prod] using Matrix.rank_le_card_width (reflectedKronecker K Q)
    · simpa only [Fintype.card_prod] using Matrix.rank_le_card_height (reflectedKronecker K Q)
  exact exists_free_of_full_reflected n H K Q hk hq hn hH (le_antisymm hcut hr')

end ReflectionGenericWitness

#print axioms exists_full_width_matrix
#print axioms exists_full_height_matrix
#print axioms reflectedKronecker_map
#print axioms full_reflected_factors
#print axioms exists_free_of_reflected

#print axioms quotient_matrix_of_range
#print axioms exists_free_of_full_reflected
#print axioms reflected_ratio_bound
#print axioms secondary_ratio_gt

#print axioms inputStack_rank_of_full_width
#print axioms freeKronecker_rank_reflection_full
#print axioms freeKronecker_full_of_reflected_full

#print axioms matrix_rank_reflection
#print axioms freeKronecker_factor
#print axioms reflectedKronecker_factor
#print axioms inputStack_mulVec_apply
#print axioms quotientStack_mulVec_apply
#print axioms inputStack_range_eq_ker
#print axioms freeKronecker_rank_reflection

#print axioms full_row_free_witness
#print axioms relation_matrix_of_kernel
#print axioms structured_transfer_from_any_free_witness

#print axioms structured_transfer_of_augmented_witness
#print axioms structured_transfer_of_free_witness

#print axioms cofactorRows_map
#print axioms evaluateThree_map
#print axioms structuredCofactorU_map
#print axioms structuredStack_map
#print axioms columnLift_map
#print axioms augmentedColumns_map

#print axioms columnLift_mulVec_apply
#print axioms columnLift_range_eq_ker
#print axioms columnLift_rank_of_full_width
#print axioms augmentedColumns_mulVec
#print axioms augmentedColumns_range
#print axioms augmented_column_rank

#print axioms rank_eq_width_of_column_independent
#print axioms initialRelation_degreeTwo
#print axioms initialRelation_degreeTwo_mulVec
#print axioms initialRelation_rank
#print axioms initialFullStack_kernel
#print axioms initialFullU_rank

#print axioms initialRelation_eval_left
#print axioms initialRelation_eval_right
#print axioms initialSelector_mul_apply
#print axioms initialSelector_det
#print axioms initialFullStack_annihilates
#print axioms initialFullCofactor_at_witness

#print axioms initialFullStack_row_independent
#print axioms rank_eq_height_of_row_independent
#print axioms initialFullStack_rank

#print axioms initialSelectedColumn_degree
#print axioms initialFirstBlock_selected_entry
#print axioms initialFirstBlock_relation
#print axioms initialFirstBlock_row_independent

#print axioms structuredStack_mul_apply
#print axioms structuredCofactor_annihilates
#print axioms structuredCofactor_at_witness

#print axioms augmented_composition_rank
#print axioms range_eq_ker_of_rank_sum
#print axioms augmented_range_rank
#print axioms cofactorRows_mul
#print axioms cofactorRows_at_witness
#print axioms intersectionEquiv
#print axioms fixed_rank_identity
#print axioms fixed_castling
#print axioms reflected_outer_cut
end ResearchVerification.Friedland.RectH2.CastlingIdentity
