import SixOneFixedRoots138
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Literal coefficient layout of the two genuine G49A polynomial-bin
evaluation tests. Each ambient column occurs once, except the single shared
coefficient at the boundary between bins. No independent boundary copy. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {K ell m : ℕ}

abbrev Cols (F : Type*) (K ell : ℕ) := Fin K → Fin ell → F

def colOffset (s w : ℕ) (hs : s+w≤K) (i : Fin w) : Fin K := ⟨s+i.val,by omega⟩

def colPoly (s w : ℕ) (hs : s+w≤K) : Cols F K ell →ₗ[F] BinVec F ell :=
  LinearMap.pi fun j => ∑ i : Fin w,
    (monomial i.val).comp ((LinearMap.proj j : (Fin ell → F) →ₗ[F] F).comp
      (LinearMap.proj (colOffset s w hs i) : Cols F K ell →ₗ[F] (Fin ell → F)))

theorem colPoly_at (s w : ℕ) (hs : s+w≤K) (x : Cols F K ell) (j : Fin ell) :
    colPoly s w hs x j = ∑ i : Fin w,monomial i.val (x (colOffset s w hs i) j) := by
  simp [colPoly,LinearMap.sum_apply]

theorem colPoly_coeff (s w : ℕ) (hs : s+w≤K) (x : Cols F K ell) (j : Fin ell) (k : ℕ) :
    (colPoly s w hs x j).coeff k = if h : k<w then x (colOffset s w hs ⟨k,h⟩) j else 0 := by
  classical
  rw [colPoly_at,finsetSum_coeff]
  simp only [coeff_monomial]
  split_ifs with h
  · let a : Fin w := ⟨k,h⟩
    have hk (i : Fin w) : (i.val=k) ↔ i=a := ⟨fun h => by apply Fin.ext; exact h,fun h => by cases h; rfl⟩
    simp only [hk,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  · apply Finset.sum_eq_zero
    intro i _
    have ne : i.val≠k := by have := i.isLt; omega
    simp [ne]

theorem colPoly_degree (s w : ℕ) (hs : s+w≤K) (x : Cols F K ell) (j : Fin ell) :
    (colPoly s w hs x j).degree < w := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  rw [colPoly_coeff,dif_neg (Nat.not_lt.mpr hk)]

theorem colPoly_eval (s w : ℕ) (hs : s+w≤K) (x : Cols F K ell) (j : Fin ell) (t : F) :
    (colPoly s w hs x j).eval t =
      ∑ i : Fin w, x (colOffset s w hs i) j * t^(i.val) := by
  rw [colPoly_at,eval_finsetSum]
  simp only [eval_monomial]

def secondWidth (q : ℕ) (long : Bool) := q+1+(if long then 1 else 0)

def pairPoly (q : ℕ) (long : Bool) (h : q + secondWidth q long ≤ K) :
    Cols F K ell →ₗ[F] BinPair F ell :=
  (colPoly 0 (q+1) (by unfold secondWidth at h; split at h <;> omega)).prod
    (colPoly q (secondWidth q long) h)

theorem pairPoly_shape (q : ℕ) (long : Bool) (h : q+secondWidth q long≤K) (x : Cols F K ell) :
    pairPoly q long h x ∈ pairedBinShape q long := by
  have hfirst (j : Fin ell) : ((pairPoly q long h x).1 j).degree<q+1 := colPoly_degree _ _ _ _ _
  have hsecond (j : Fin ell) : ((pairPoly q long h x).2 j).degree<secondWidth q long :=
    colPoly_degree _ _ _ _ _
  have hboundary (j : Fin ell) :
      ((pairPoly q long h x).1 j).coeff q=((pairPoly q long h x).2 j).coeff 0 := by
    change (colPoly 0 (q+1) _ x j).coeff q=(colPoly q (secondWidth q long) h x j).coeff 0
    rw [colPoly_coeff,colPoly_coeff,dif_pos (Nat.lt_succ_self q),dif_pos (by unfold secondWidth; omega)]
    apply congrArg (fun k : Fin K => x k j)
    apply Fin.ext
    simp [colOffset]
  simp only [pairedBinShape,degreeBound,Submodule.mem_inf,Submodule.mem_prod,
    Submodule.mem_iInf,Submodule.mem_comap,mem_degreeLT,LinearMap.proj_apply,
    LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.fst_apply,
    LinearMap.snd_apply,lcoeff_apply,sub_eq_zero]
  exact ⟨⟨hfirst,hsecond⟩,hboundary⟩

def twoPlacedTests (q : ℕ) (long : Bool) (h : q+secondWidth q long≤K)
    (t : Fin m → F) (z : Fin m → Fin ell → F) :
    Cols F K ell →ₗ[F] ((Fin m → F) × (Fin m → F)) :=
  ((LinearMap.pi (fun i => (rootRow (t i) (z i)).comp (LinearMap.fst F _ _))).prod
    (LinearMap.pi (fun i => (rootRow (t i) (z i)).comp (LinearMap.snd F _ _)))).comp
      (pairPoly q long h)

theorem twoPlacedTests_ker (q : ℕ) (long : Bool) (h : q+secondWidth q long≤K)
    (t : Fin m → F) (z : Fin m → Fin ell → F) (x : LinearMap.ker (twoPlacedTests q long h t z)) :
    pairPoly q long h x.val ∈ pairedEvalKernel t z q long := by
  apply (pairedEvalKernel_mem t z q long _).2
  refine ⟨pairPoly_shape q long h x.val,fun i => ⟨?_,?_⟩⟩
  · have he := congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp x.property)) i
    change rootRow (t i) (z i) (pairPoly q long h x.val).1=0 at he
    exact (rootRow_apply (t i) (z i) _).symm.trans he
  · have he := congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp x.property)) i
    change rootRow (t i) (z i) (pairPoly q long h x.val).2=0 at he
    exact (rootRow_apply (t i) (z i) _).symm.trans he

theorem pairPoly_prefix_zero (q : ℕ) (long : Bool) (h : q+secondWidth q long≤K)
    (x : Cols F K ell) (hx : pairPoly q long h x=0)
    (k : Fin K) (hk : k.val<q+secondWidth q long) (j : Fin ell) :
    x k j=0 := by
  by_cases hk' : k.val<q+1
  · have he := congrArg (fun f : BinPair F ell => (f.1 j).coeff k.val) hx
    change (colPoly 0 (q+1) _ x j).coeff k.val=(0:Polynomial F).coeff _ at he
    rw [colPoly_coeff,dif_pos hk',coeff_zero] at he
    simpa [colOffset] using he
  · let l := k.val-q
    have hl : l<secondWidth q long := by omega
    have he := congrArg (fun f : BinPair F ell => (f.2 j).coeff l) hx
    change (colPoly q (secondWidth q long) h x j).coeff l=(0:Polynomial F).coeff _ at he
    rw [colPoly_coeff,dif_pos hl,coeff_zero] at he
    convert he using 2
    exact Fin.ext (by unfold l colOffset; simp; omega)

#print axioms colPoly_coeff
#print axioms colPoly_eval
#print axioms pairPoly_shape
#print axioms twoPlacedTests_ker
#print axioms pairPoly_prefix_zero
end
end RectangularH3.FirstAxes.SixOne
