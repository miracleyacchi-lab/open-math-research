import U2AnyActualUnrestrictedRawFieldPeriodConstrainsTheSumOfTheTrueMarkedNativePolarDimensionsWithNoGenericityAssumptionDec26R4
import Mathlib.Logic.Equiv.Fintype
namespace RectangularH3.Gale
open RawArbitraryFieldDimensionDec26 LinearMap Submodule Module
open scoped BigOperators
noncomputable section
/-- Identically the same form, the same unrestricted full polynomial kernel,
and the same two physical partial derivative kernels. Only the global order
of the original marked pairs changes. This is valid over arbitrary fields. -/
theorem u2_permuting_only_the_complete_original_rank_list_preserves_its_same_physical_full_kernel_and_every_corresponding_original_double_polar_dec27
 {K:Type*}[Field K]{a b r:ℕ}(x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(σ:Equiv.Perm (Fin r)):
 full (x∘σ) (y∘σ)=full x y ∧ ∀i,both (x∘σ) (y∘σ) i=both x y (σ i):=by
 have eq:full (x∘σ) (y∘σ)=full x y:=by
  ext F
  change (allmarks (x∘σ) (y∘σ)) F=0 ↔ allmarks x y F=0
  constructor
  · intro h;funext j
    obtain ⟨i,rfl⟩:=σ.surjective j
    exact congrFun h i
  · intro h;funext i;exact congrFun h (σ i)
 refine ⟨eq,fun i=>?_⟩
 unfold both
 rw [eq]
 rfl
/-- The bare before-mark pair condition, without a choice of special coordinates.
The sender quantities are the unaugmented native kernel tuples; on the same
pair of banks the receiver quotient, directness and (14) use the true subspaces.
There is no hypothesis that all charts are the same at a fixed point. -/
def U2TrueQuotientPairWithinItsOwnFullMarkedKernelDec27
 {K:Type*}[Field K]{I J:Type*}[Fintype I][Fintype J]{a b:ℕ}
 (A:Submodule K (Bank K a b))(U:I→Submodule K (Bank K a b))(W:J→Submodule K (Bank K a b))
 (t s:ℕ):Prop:=
 let U0:I→Submodule K A:=fun i=>(U i).comap A.subtype
 let W0:J→Submodule K A:=fun j=>(W j).comap A.subtype
 let Z:Submodule K (I→A):=
   Submodule.pi Set.univ U0 ⊓ (∑ i:I,(LinearMap.proj i:(I→A)→ₗ[K]A)).ker
 let D:Submodule K A:=⨆j:J,W0 j
 finrank K Z=t ∧ finrank K (A⧸D)=s ∧
 (∀u:J→A,(∀j,u j∈W0 j)→(∑j,u j)=0→∀j,u j=0) ∧
 ∀z:Z,z≠0→span K (Set.range z.val)⊔D=⊤
/-- Constructing the genuine successful marked pair for arbitrary choices of
sender and receiver owner labels reduces to exactly ONE canonical embedding.
Different labelled witnesses can then enter the genuine generic-locus proof;
this theorem ALONE does not claim that all those witnesses coincide. -/
theorem u2_before_generic_gluing_the_entire_literal_unrounded_mixed_sender_receiver_chart_for_every_two_disjoint_label_groups_is_implied_by_the_one_canonical_original_bundle_dec27
 {K:Type*}[Field K]{I J:Type*}[Fintype I][Fintype J]{a b r t s:ℕ}
 (labels:(I⊕J)↪Fin r)(x:Fin r→Fin a→K)(y:Fin r→Fin b→K)
 (one:U2TrueQuotientPairWithinItsOwnFullMarkedKernelDec27 (full x y)
   (fun i=>both x y (labels (.inl i))) (fun j=>both x y (labels (.inr j))) t s):
 ∀another:(I⊕J)↪Fin r,∃σ:Equiv.Perm (Fin r),(∀i,σ (another i)=labels i) ∧
   U2TrueQuotientPairWithinItsOwnFullMarkedKernelDec27 (full (x∘σ) (y∘σ))
    (fun i=>both (x∘σ) (y∘σ) (another (.inl i))) (fun j=>both (x∘σ) (y∘σ) (another (.inr j))) t s:=by
 intro another
 obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair another labels another.injective labels.injective
 obtain ⟨same,owners⟩:=u2_permuting_only_the_complete_original_rank_list_preserves_its_same_physical_full_kernel_and_every_corresponding_original_double_polar_dec27 x y σ
 exact ⟨σ,hσ,by simpa only [same,owners,hσ] using one⟩
end
end RectangularH3.Gale
