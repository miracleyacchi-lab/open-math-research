import EndpointAction

namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks CanonicalMatrix Module LinearMap
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ}

def inBlock (l : K → ℕ) (s : I → ℕ) (k : K) (i : I) :
    (Output l × Input s → ℂ) →ₗ[ℂ] (In (l k) (s i) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun p => (⟨k,p.1⟩,⟨i,p.2⟩))

def outBlock (l : K → ℕ) (s : I → ℕ) (k : K) (i : I) :
    (Input l × Output s → ℂ) →ₗ[ℂ] (Out (l k) (s i) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun p => (⟨k,p.1⟩,⟨i,p.2⟩))

def asMatrix (l : K → ℕ) (s : I → ℕ) :
    (Output l × Input s → ℂ) ≃ₗ[ℂ] Matrix (Input s) (Output l) ℂ where
  toFun x := fun i j => x (j,i)
  invFun X := fun p => X p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem to_paired (l : K → ℕ) (s : I → ℕ) (x : Output l × Input s → ℂ)
    (u : Input l) (v : Output s) :
    (pathBase l s).mulVec x (u,v) = paired s l (asMatrix l s x) v u := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pathBase,paired,Matrix.add_apply,
    Matrix.mul_apply,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·) <;>
    apply Finset.sum_congr rfl <;> intro a _ <;>
    apply Finset.sum_congr rfl <;> intro b _ <;>
    change _ = (_ * x (a,b))*_ <;> ring

theorem base_eval (l : K → ℕ) (s : I → ℕ) (k : K) (i : I) (x : Output l × Input s → ℂ) :
    outBlock l s k i ((pathBase l s).mulVec x) =
    (pair (l k) (s i)).mulVec (inBlock l s k i x) := by
  funext q
  exact (to_paired l s x ⟨k,q.1⟩ ⟨i,q.2⟩).trans (block_action s l (asMatrix l s x) i k q.2 q.1)

theorem zero_iff (l : K → ℕ) (s : I → ℕ) (x : Output l × Input s → ℂ) :
    x ∈ ker (pathBase l s).mulVecLin ↔ asMatrix l s x ∈ ker (GroupedPathKernel.pairedLin s l) := by
  rw [mem_ker,mem_ker]
  constructor
  · intro h
    apply Matrix.ext
    intro v u
    exact (to_paired l s x u v).symm.trans (congrFun h (u,v))
  · intro h
    funext p
    exact (to_paired l s x p.1 p.2).trans (congrFun (congrFun h p.2) p.1)

theorem base_nullity (l : K → ℕ) (s : I → ℕ) :
    finrank ℂ (ker (pathBase l s).mulVecLin)=∑ a : K, ∑ i : I, (s i-l a) := by
  let e := asMatrix l s
  let F : ker (pathBase l s).mulVecLin ≃ₗ[ℂ] ker (GroupedPathKernel.pairedLin s l) := {
    toFun := fun x => ⟨e x.val,(zero_iff l s _).mp x.property⟩
    invFun := fun X => ⟨e.symm X.val,(zero_iff l s _).mpr (by
      change e (e.symm X.val) ∈ _
      rw [e.apply_symm_apply]
      exact X.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply _)
    map_add' := fun x y => Subtype.ext (map_add e _ _)
    map_smul' := fun c x => Subtype.ext (map_smul e _ _) }
  rw [F.finrank_eq,GroupedPathKernel.grouped_kernel_dimension,Finset.sum_comm]

theorem projection_kills (l : K → ℕ) (s : I → ℕ) (a : K) (i : I)
    (d : ℕ) (hs : s i ≤ d) (hl : d < l a) :
    ((readDiag (l a) (s i) d).comp (outBlock l s a i)).comp (pathBase l s).mulVecLin=0 := by
  apply LinearMap.ext
  intro x
  change (readDiag _ _ _) (outBlock l s a i ((pathBase l s).mulVec x))=0
  rw [base_eval]
  exact LinearMap.congr_fun (read_kills hs hl) _
#print axioms base_nullity
#print axioms projection_kills
end
end ResearchVerification.Friedland.RectH2.Chain
