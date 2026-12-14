import ProjectedArray
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000
variable {V W V' W' : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

def replicateMap (ι : Type) (A : V →ₗ[ℂ] W) : (ι → V) →ₗ[ℂ] (ι → W) :=
  LinearMap.pi fun i => A.comp (LinearMap.proj i)

def kerRep (ι : Type) (A : V →ₗ[ℂ] W) : ker (replicateMap ι A) ≃ₗ[ℂ] (ι → ker A) where
  toFun x i := ⟨x.val i,mem_ker.mpr (congrFun (mem_ker.mp x.property) i)⟩
  invFun z := ⟨fun i => (z i).val,mem_ker.mpr (funext fun i => mem_ker.mp (z i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kerPair (A : V →ₗ[ℂ] W) (B : V' →ₗ[ℂ] W') :
    ker (A.prodMap B) ≃ₗ[ℂ] (ker A × ker B) where
  toFun x := (⟨x.val.1,mem_ker.mpr (congrArg Prod.fst (mem_ker.mp x.property))⟩,
    ⟨x.val.2,mem_ker.mpr (congrArg Prod.snd (mem_ker.mp x.property))⟩)
  invFun z := ⟨(z.1.val,z.2.val),mem_ker.mpr
    (Prod.ext (mem_ker.mp z.1.property) (mem_ker.mp z.2.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Counts (A : V →ₗ[ℂ] W) (k c : ℕ) :=
  finrank ℂ (ker A)=k ∧ finrank ℂ W+k=finrank ℂ V+c

theorem pair_counts (l s : ℕ) : Counts (pair l s).mulVecLin (s-l) (l-s) := by
  refine ⟨kernel_dimension l s,?_⟩
  simp only [In,Out,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_add,Nat.add_mul,mul_one,one_mul]
  omega

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
variable {A : V →ₗ[ℂ] W} {B : V' →ₗ[ℂ] W'} {k c k' c' : ℕ}

theorem Counts.join (ha : Counts A k c) (hb : Counts B k' c') :
    Counts (A.prodMap B) (k+k') (c+c') := by
  rcases ha with ⟨h,h'⟩
  rcases hb with ⟨g,g'⟩
  constructor
  · rw [(kerPair A B).finrank_eq,finrank_prod,h,g]
  · rw [finrank_prod,finrank_prod];omega

theorem Counts.many (ha : Counts A k c) (ι : Type) [Fintype ι] :
    Counts (replicateMap ι A) (Fintype.card ι*k) (Fintype.card ι*c) := by
  constructor
  · rw [(kerRep ι A).finrank_eq,finrank_pi_fintype,ha.1];simp
  · simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rw [← Nat.mul_add,← Nat.mul_add,ha.2]

omit [FiniteDimensional ℂ W] in
theorem Counts.ranks (ha : Counts A k c) :
    finrank ℂ (ker A)=k ∧ finrank ℂ W-finrank ℂ (LinearMap.range A)=c := by
  have h := finrank_range_add_finrank_ker A
  rcases ha with ⟨h1,h2⟩
  exact ⟨h1,by omega⟩

#print axioms pair_counts
#print axioms Counts.join
#print axioms Counts.many
end
end ResearchVerification.Friedland.RectH2.Chain
