import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.SmallWide.RepChart153
open Matrix Submodule
open scoped BigOperators Matrix
noncomputable section

variable {R F K J : Type*} [CommRing R]
variable [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]

/-- For [A B], the literal kernel frame with lower block det(A) I.
It is polynomial even at singular pivots. -/
def pivotKernel (A : Matrix K K R) (B : Matrix K J R) :
    Matrix (K⊕J) J R :=
  Matrix.fromRows (-(A.adjugate*B)) (A.det • (1 : Matrix J J R))

theorem pivotKernel_killed (A : Matrix K K R) (B : Matrix K J R) :
    Matrix.fromCols A B * pivotKernel A B=0 := by
  unfold pivotKernel
  rw [Matrix.fromCols_mul_fromRows,Matrix.mul_neg,← Matrix.mul_assoc A A.adjugate B,Matrix.mul_adjugate,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,neg_add_cancel]

omit [Fintype J] in
theorem pivotKernel_map {S : Type*} [CommRing S] (φ : R→+* S)
    (A : Matrix K K R) (B : Matrix K J R) :
    (pivotKernel A B).map φ = pivotKernel (A.map φ) (B.map φ) := by
  have ha : (A.map φ).adjugate=A.adjugate.map φ := (RingHom.map_adjugate φ A).symm
  have hd : (A.map φ).det=φ A.det := (RingHom.map_det φ A).symm
  ext i j
  cases i with
  | inl i =>
    change φ (-(A.adjugate*B) i j)= -((A.map φ).adjugate*(B.map φ)) i j
    rw [ha,← Matrix.map_mul,map_neg]
    rfl
  | inr i =>
    change φ (A.det*(1 : Matrix J J R) i j)=(A.map φ).det*(1 : Matrix J J S) i j
    rw [hd,map_mul]
    simp [Matrix.one_apply]

variable [Field F]

private theorem pivot_inr (A : Matrix K K F) (B : Matrix K J F) (z : J→F) (j : J) :
    (pivotKernel A B).mulVec z (.inr j)=A.det*z j := by
  have hh := congrFun (Matrix.fromRows_mulVec (-(A.adjugate*B)) (A.det • (1 : Matrix J J F)) z)
    (Sum.inr j)
  change (pivotKernel A B).mulVec z (.inr j)=((A.det • (1 : Matrix J J F)).mulVec z) j at hh
  rw [Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  exact hh

private theorem pivot_inl (A : Matrix K K F) (B : Matrix K J F) (z : J→F) (k : K) :
    (pivotKernel A B).mulVec z (.inl k)=-((A.adjugate*B).mulVec z) k := by
  have hh := congrFun (Matrix.fromRows_mulVec (-(A.adjugate*B)) (A.det • (1 : Matrix J J F)) z)
    (Sum.inl k)
  change (pivotKernel A B).mulVec z (.inl k)=(-(A.adjugate*B)).mulVec z k at hh
  rw [Matrix.neg_mulVec] at hh
  exact hh

/-- The same polynomial frame parametrizes the ENTIRE full/secondary
kernel whenever its literal pivot is nonzero; no freedom is asserted
for arbitrary unrelated target quotient matrices. -/
theorem pivotKernel_exact (A : Matrix K K F) (B : Matrix K J F) (hA : A.det≠0) :
    Function.Injective (pivotKernel A B).mulVec ∧
      LinearMap.range (pivotKernel A B).mulVecLin=
        LinearMap.ker (Matrix.fromCols A B).mulVecLin := by
  constructor
  · intro z w h
    funext j
    have hh := congrFun h (Sum.inr j)
    rw [pivot_inr,pivot_inr] at hh
    exact mul_left_cancel₀ hA hh
  · apply le_antisymm
    · intro x hx
      obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
      change (Matrix.fromCols A B).mulVec ((pivotKernel A B).mulVec z)=0
      rw [Matrix.mulVec_mulVec,pivotKernel_killed,Matrix.zero_mulVec]
    · intro x hx
      have h : A.mulVec (x ∘ Sum.inl) + B.mulVec (x ∘ Sum.inr)=0 := by
        have he := LinearMap.mem_ker.mp hx
        change (Matrix.fromCols A B).mulVec x=0 at he
        rwa [Matrix.fromCols_mulVec] at he
      have hh := congrArg (Matrix.mulVec A.adjugate) h
      rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
        Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
      have hrel : (A.adjugate*B).mulVec (x ∘ Sum.inr)=-(A.det • (x ∘ Sum.inl)) :=
        eq_neg_of_add_eq_zero_right hh
      let z : J→F := A.det⁻¹ • (x ∘ Sum.inr)
      refine LinearMap.mem_range.mpr ⟨z,?_⟩
      change (pivotKernel A B).mulVec z=x
      funext q
      cases q with
      | inl k =>
        rw [pivot_inl]
        change -((A.adjugate*B).mulVec (A.det⁻¹ • (x ∘ Sum.inr))) k=x (.inl k)
        rw [Matrix.mulVec_smul,hrel,smul_neg,smul_smul,inv_mul_cancel₀ hA,one_smul]
        simp
      | inr j =>
        rw [pivot_inr]
        change A.det*(A.det⁻¹*x (.inr j))=x (.inr j)
        rw [← mul_assoc,mul_inv_cancel₀ hA,one_mul]

#print axioms pivotKernel_killed
#print axioms pivotKernel_map
#print axioms pivotKernel_exact
end
end RectangularH3.SmallWide.RepChart153

namespace RectangularH3.SmallWide.RepChart153
open Matrix Submodule
open scoped Matrix
noncomputable section
variable {R F B N K W X : Type*} [CommRing R]
variable [Fintype N] [DecidableEq N]

/-- Two square completions of the literal source and physical marked columns.
This is one polynomial right change of basis, with no inverse denominator. -/
def alignOwner (phys src : Matrix N N R) : Matrix N N R :=
  phys*src.adjugate

theorem alignOwner_eq (phys src : Matrix N N R) :
    alignOwner phys src*src=src.det • phys := by
  unfold alignOwner
  rw [mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,mul_one]

theorem alignOwner_map {S : Type*} [CommRing S] (φ : R→+* S) (phys src : Matrix N N R) :
    (alignOwner phys src).map φ=alignOwner (phys.map φ) (src.map φ) := by
  unfold alignOwner
  rw [Matrix.map_mul]
  have h : (src.map φ).adjugate=src.adjugate.map φ := (RingHom.map_adjugate φ src).symm
  rw [h]

theorem align_marked_columns (phys src : Matrix N N R) (ι : W→N) :
    alignOwner phys src*(src.submatrix id ι)=src.det • phys.submatrix id ι := by
  calc
    _ = (alignOwner phys src*src).submatrix id ι := by
      symm
      simpa only [Matrix.submatrix_id_id] using
        Matrix.submatrix_mul (alignOwner phys src) src id id ι Function.bijective_id
    _ = _ := by rw [alignOwner_eq]; rfl

variable [Field F]

theorem alignOwner_invertible (phys src : Matrix N N F) (hp : phys.det≠0) (hs : src.det≠0) :
    IsUnit (alignOwner phys src) := by
  refine Matrix.mulVec_surjective_iff_isUnit.mp ?_
  have hphys := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hp.isUnit)
  intro y
  obtain ⟨x,hx⟩ := hphys y
  refine ⟨src.mulVec (src.det⁻¹ • x),?_⟩
  rw [Matrix.mulVec_mulVec,alignOwner_eq,Matrix.smul_mulVec,Matrix.mulVec_smul,
    smul_smul,mul_inv_cancel₀ hs,one_smul,hx]

/- Marked source rows are exactly the kernel of the actual transported
full projection. The proof works directly with physical and source
coordinate maps, not with dimension interpolation. -/
omit [DecidableEq N] in
theorem transported_kernel_exact [Fintype W]
    (A : Matrix K N F) (P C : Matrix N W F) (L : Matrix N N F) (δ : F) (hδ : δ≠0)
    (hL : Function.Injective L.mulVec) (hLC : L*C=δ • P)
    (hP : LinearMap.range P.mulVecLin=LinearMap.ker A.mulVecLin) :
    LinearMap.range C.mulVecLin=LinearMap.ker (A*L).mulVecLin := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hx
    change (A*L).mulVec (C.mulVec u)=0
    have hzero : A.mulVec (P.mulVec u)=0 := by
      have hm : P.mulVec u∈LinearMap.range P.mulVecLin := LinearMap.mem_range.mpr ⟨u,rfl⟩
      rw [hP] at hm
      exact LinearMap.mem_ker.mp hm
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hLC,Matrix.mul_smul,Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec,hzero,smul_zero]
  · intro x hx
    have hAx : A.mulVec (L.mulVec x)=0 := by
      have hh := LinearMap.mem_ker.mp hx
      change (A*L).mulVec x=0 at hh
      rwa [← Matrix.mulVec_mulVec] at hh
    have hPx : L.mulVec x∈LinearMap.range P.mulVecLin := by
      rw [hP]
      exact LinearMap.mem_ker.mpr hAx
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hPx
    let z := δ⁻¹ • y
    refine LinearMap.mem_range.mpr ⟨z,?_⟩
    change C.mulVec z=x
    apply hL
    rw [Matrix.mulVec_mulVec,hLC,Matrix.smul_mulVec]
    change δ • P.mulVec (δ⁻¹ • y)=L.mulVec x
    rw [Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hδ,one_smul]
    exact hy

/-- One and the same raw owner matrix is used at both physical targets.
Source W is the chosen full-kernel set of columns; source Z is the
chosen polynomial Cauchy-mark set. Both incidences hold on the
common determinant chart after the explicit basis alignment. -/
theorem one_owner_two_marked_targets [Fintype B] [Fintype W] [Fintype X]
    (Y : Matrix B N F) (P₁ : Matrix K B F) (P₂ : Matrix J B F)
    (phys src : Matrix N N F) (full : W→N) (secondary : X→N)
    (hp : phys.det≠0) (hs : src.det≠0)
    (hfull : LinearMap.range (phys.submatrix id full).mulVecLin =
      LinearMap.ker (P₁*Y).mulVecLin)
    (hsecondary : (P₂*Y)*(phys.submatrix id secondary)=0) :
    let Yn := Y*alignOwner phys src
    LinearMap.range Yn.mulVecLin=LinearMap.range Y.mulVecLin ∧
    LinearMap.range (src.submatrix id full).mulVecLin =
      LinearMap.ker (P₁*Yn).mulVecLin ∧
    (P₂*Yn)*(src.submatrix id secondary)=0 := by
  let L := alignOwner phys src
  have hL := alignOwner_invertible phys src hp hs
  have hS := Matrix.mulVec_surjective_iff_isUnit.mpr hL
  have hI := Matrix.mulVec_injective_iff_isUnit.mpr hL
  refine ⟨?_,?_ ,?_⟩
  · change LinearMap.range (Y*L).mulVecLin=LinearMap.range Y.mulVecLin
    rw [Matrix.mulVecLin_mul,LinearMap.range_comp,LinearMap.range_eq_top.mpr hS,Submodule.map_top]
  · have hh := transported_kernel_exact (P₁*Y) (phys.submatrix id full)
      (src.submatrix id full) L src.det hs hI (align_marked_columns phys src full) hfull
    change LinearMap.range (src.submatrix id full).mulVecLin=LinearMap.ker (P₁*(Y*L)).mulVecLin
    rwa [Matrix.mul_assoc] at hh
  · change (P₂*(Y*L))*(src.submatrix id secondary)=0
    rw [← Matrix.mul_assoc P₂ Y L,Matrix.mul_assoc (P₂*Y) L (src.submatrix id secondary),
      align_marked_columns,Matrix.mul_smul,hsecondary,smul_zero]

#print axioms alignOwner_eq
#print axioms alignOwner_map
#print axioms transported_kernel_exact
#print axioms one_owner_two_marked_targets
end
end RectangularH3.SmallWide.RepChart153

namespace RectangularH3.SmallWide.RepChart153
open Matrix Submodule
open scoped BigOperators Matrix
noncomputable section
variable {R F K E B A J D W : Type*} [CommRing R] [Fintype K] [DecidableEq K]

def poleProduct (s : K→R) (t : R) : R :=
  ∏ i,(s i-t)

def sourceCauchyNum (s : K→R) (t : R) (C : Matrix K W R) : Matrix K W R :=
  Matrix.of fun i j => (∏ u ∈ Finset.univ.erase i,(s u-t))*C i j

def sourceCoreOnly {E : Type*} (C : Matrix K W R) : Matrix (K⊕E) W R :=
  Matrix.fromRows C 0

theorem sourceCauchyNum_map {R' : Type*} [CommRing R'] (f : R→+* R')
    (s : K→R) (t : R) (C : Matrix K W R) :
    (sourceCauchyNum s t C).map f=sourceCauchyNum (f ∘ s) (f t) (C.map f) := by
  ext i j
  change f ((∏ u ∈ Finset.univ.erase i,(s u-t))*C i j)=
    (∏ u ∈ Finset.univ.erase i,(f (s u)-f t))*f (C i j)
  simp only [map_mul,map_prod,map_sub]

variable [Field F]

def sourceCauchy (s : K→F) (t : F) (C : Matrix K W F) : Matrix K W F :=
  Matrix.of fun i j => (s i-t)⁻¹*C i j

theorem sourceCauchyNum_eq (s : K→F) (t : F) (C : Matrix K W F)
    (h : ∀ i,s i≠t) :
    sourceCauchyNum s t C=poleProduct s t • sourceCauchy s t C := by
  ext i j
  let rest : F := ∏ u ∈ Finset.univ.erase i,(s u-t)
  have hp : s i-t≠0 := sub_ne_zero.mpr (h i)
  have hprod : poleProduct s t=rest*(s i-t) := by
    change (∏ u,(s u-t))=(∏ u ∈ Finset.univ.erase i,(s u-t))*(s i-t)
    exact (Finset.prod_erase_mul Finset.univ (fun u => s u-t) (Finset.mem_univ i)).symm
  change rest*C i j=poleProduct s t*((s i-t)⁻¹*C i j)
  rw [hprod]
  field_simp

omit [Fintype K] [DecidableEq K] in
theorem sourceCoreOnly_smul (c : F) (C : Matrix K W F) :
    (sourceCoreOnly (c • C) : Matrix (K⊕E) W F)=c • sourceCoreOnly C := by
  ext i j
  cases i with
  | inl i => rfl
  | inr i =>
    change 0=c*0
    rw [mul_zero]

omit [DecidableEq K] in
theorem poleProduct_ne (s : K→F) (t : F) (h : ∀ i,s i≠t) : poleProduct s t≠0 := by
  unfold poleProduct
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (h i)

/-- On the **one actual owner frame**, W is the exact full-target
kernel and the exceptional Cauchy W' is killed in the actual secondary
projection. Clearing denominators in the common raw chart has no effect
on that secondary vanishing assertion. -/
theorem one_actual_rep_cauchy_source [Fintype E] [Fintype B] [Fintype D] [Fintype W] [DecidableEq E]
    (Y : Matrix B (K⊕E) F) (P₁ : Matrix A B F) (P₂ : Matrix J B F)
    (phys src : Matrix (K⊕E) (K⊕E) F) (full : D→K⊕E) (secondary : W→K⊕E)
    (basisW : Matrix K D F) (basisW' : Matrix K W F) (s : K→F) (t : F)
    (hp : phys.det≠0) (hs : src.det≠0) (h₀ : ∀ i,s i≠t)
    (hsrc₁ : src.submatrix id full=sourceCoreOnly basisW)
    (hsrc₂ : src.submatrix id secondary=sourceCoreOnly (sourceCauchyNum s t basisW'))
    (hfull : LinearMap.range (phys.submatrix id full).mulVecLin = LinearMap.ker (P₁*Y).mulVecLin)
    (hsecondary : (P₂*Y)*(phys.submatrix id secondary)=0) :
    let Yn := Y*alignOwner phys src
    LinearMap.range Yn.mulVecLin=LinearMap.range Y.mulVecLin ∧
    LinearMap.range ((sourceCoreOnly basisW : Matrix (K⊕E) D F)).mulVecLin=
       LinearMap.ker (P₁*Yn).mulVecLin ∧
    (P₂*Yn)*(sourceCoreOnly (sourceCauchy s t basisW') : Matrix (K⊕E) W F)=0 := by
  obtain ⟨hy,hW,hS⟩ :=
    one_owner_two_marked_targets Y P₁ P₂ phys src full secondary hp hs hfull hsecondary
  rw [hsrc₁] at hW
  rw [hsrc₂,sourceCauchyNum_eq s t basisW' h₀,sourceCoreOnly_smul,Matrix.mul_smul] at hS
  refine ⟨hy,hW,?_⟩
  let Yn := Y*alignOwner phys src
  let M : Matrix J W F := (P₂*Yn)*(sourceCoreOnly (sourceCauchy s t basisW') : Matrix (K⊕E) W F)
  change M=0
  have hM : poleProduct s t • M=0 := hS
  ext i j
  have he := congrFun (congrFun hM i) j
  change poleProduct s t * M i j=0 at he
  exact (mul_eq_zero.mp he).resolve_left (poleProduct_ne s t h₀)

#print axioms sourceCauchyNum_map
#print axioms sourceCauchyNum_eq
#print axioms one_actual_rep_cauchy_source
end
end RectangularH3.SmallWide.RepChart153

namespace RectangularH3.SmallWide.RepChart153
open Matrix Submodule
open scoped BigOperators Matrix
noncomputable section
variable {R F K D N : Type*} [CommRing R] [Fintype K] [Fintype D]
variable [DecidableEq K] [DecidableEq D]

def pivotLeft (Z : Matrix K N R) (e : N≃K⊕D) : Matrix K K R :=
  Z.submatrix id (e.symm ∘ Sum.inl)

def pivotRight (Z : Matrix K N R) (e : N≃K⊕D) : Matrix K D R :=
  Z.submatrix id (e.symm ∘ Sum.inr)

def rawKernelFrame (Z : Matrix K N R) (e : N≃K⊕D) : Matrix N D R :=
  (pivotKernel (pivotLeft Z e) (pivotRight Z e)).submatrix e id

omit [Fintype D] in
theorem rawKernelFrame_map {S : Type*} [CommRing S] (f : R→+* S)
    (Z : Matrix K N R) (e : N≃K⊕D) :
    (rawKernelFrame Z e).map f=rawKernelFrame (Z.map f) e := by
  have h₁ : pivotLeft (Z.map f) e=(pivotLeft Z e).map f := rfl
  have h₂ : pivotRight (Z.map f) e=(pivotRight Z e).map f := rfl
  unfold rawKernelFrame
  rw [h₁,h₂,← pivotKernel_map]
  rfl

variable [Field F] [Fintype N]

/-- Arbitrary coordinate labels use the same pivot chart; the mark space
in the original label index set is exactly the whole physical kernel. -/
theorem rawKernelFrame_exact (Z : Matrix K N F) (e : N≃K⊕D)
    (h : (pivotLeft Z e).det≠0) :
    Function.Injective (rawKernelFrame Z e).mulVec ∧
      LinearMap.range (rawKernelFrame Z e).mulVecLin=LinearMap.ker Z.mulVecLin := by
  let A := pivotLeft Z e
  let B := pivotRight Z e
  let C := pivotKernel A B
  have hAB : Matrix.fromCols A B=Z.submatrix id e.symm := by
    ext k l
    cases l <;> rfl
  have ho (z : D→F) : (rawKernelFrame Z e).mulVec z=(C.mulVec z) ∘ e := by
    exact Matrix.submatrix_mulVec_equiv C z e (Equiv.refl D)
  have hz (x : N→F) : (Matrix.fromCols A B).mulVec (x ∘ e.symm)=Z.mulVec x := by
    rw [hAB,Matrix.submatrix_mulVec_equiv]
    have he : (x ∘ e.symm) ∘ e.symm.symm=x := by
      funext n
      simp [Function.comp_apply]
    rw [he]
    rfl
  obtain ⟨hi,hC⟩ := pivotKernel_exact A B h
  constructor
  · intro u v huv
    apply hi
    rw [ho,ho] at huv
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun huv i
  · apply le_antisymm
    · intro x hx
      obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
      change Z.mulVec ((rawKernelFrame Z e).mulVec z)=0
      rw [← hz,ho]
      have he : (C.mulVec z ∘ e) ∘ e.symm=C.mulVec z := by
        funext j
        simp [Function.comp_apply]
      rw [he]
      have hm : C.mulVec z∈LinearMap.range C.mulVecLin := LinearMap.mem_range.mpr ⟨z,rfl⟩
      rw [hC] at hm
      exact LinearMap.mem_ker.mp hm
    · intro x hx
      have hh : x ∘ e.symm∈LinearMap.ker (Matrix.fromCols A B).mulVecLin := by
        apply LinearMap.mem_ker.mpr
        change (Matrix.fromCols A B).mulVec (x ∘ e.symm)=0
        rw [hz]
        exact LinearMap.mem_ker.mp hx
      rw [← hC] at hh
      obtain ⟨z,hz⟩ := LinearMap.mem_range.mp hh
      refine LinearMap.mem_range.mpr ⟨z,?_⟩
      change (rawKernelFrame Z e).mulVec z=x
      rw [ho]
      change C.mulVec z=x ∘ e.symm at hz
      rw [hz]
      funext i
      simp [Function.comp_apply]

#print axioms rawKernelFrame_map
#print axioms rawKernelFrame_exact
end
end RectangularH3.SmallWide.RepChart153

namespace RectangularH3.SmallWide.RepChart153
open Matrix Submodule
open scoped BigOperators Matrix
noncomputable section
variable {R F I C D W Z : Type*} [CommRing R]

def completeColumns (e : C≃D⊕(W⊕Z)) (F₁ : Matrix I D R)
    (F₂ : Matrix I W R) (free : Matrix I Z R) : Matrix I C R :=
  (Matrix.fromCols F₁ (Matrix.fromCols F₂ free)).submatrix id e

omit [CommRing R] in
theorem completeColumns_first (e : C≃D⊕(W⊕Z)) (F₁ : Matrix I D R)
    (F₂ : Matrix I W R) (free : Matrix I Z R) :
    (completeColumns e F₁ F₂ free).submatrix id (e.symm ∘ Sum.inl)=F₁ := by
  ext i j
  change Matrix.fromCols F₁ (Matrix.fromCols F₂ free) i (e (e.symm (.inl j)))=F₁ i j
  rw [e.apply_symm_apply]
  rfl

omit [CommRing R] in
theorem completeColumns_second (e : C≃D⊕(W⊕Z)) (F₁ : Matrix I D R)
    (F₂ : Matrix I W R) (free : Matrix I Z R) :
    (completeColumns e F₁ F₂ free).submatrix id (e.symm ∘ Sum.inr ∘ Sum.inl)=F₂ := by
  ext i j
  change Matrix.fromCols F₁ (Matrix.fromCols F₂ free) i (e (e.symm (.inr (.inl j))))=F₂ i j
  rw [e.apply_symm_apply]
  rfl

theorem completeColumns_map {S : Type*} [CommRing S] (f : R→+* S)
    (e : C≃D⊕(W⊕Z)) (F₁ : Matrix I D R) (F₂ : Matrix I W R) (free : Matrix I Z R) :
    (completeColumns e F₁ F₂ free).map f=
      completeColumns e (F₁.map f) (F₂.map f) (free.map f) := by
  ext i j
  change f (Matrix.fromCols F₁ (Matrix.fromCols F₂ free) i (e j))=
    Matrix.fromCols (F₁.map f) (Matrix.fromCols (F₂.map f) (free.map f)) i (e j)
  rcases e j with a|a
  · rfl
  · cases a <;> rfl

variable [Field F]

theorem rawKernelFrame_selected_killed {K N D' : Type*}
    [Fintype K] [Fintype N] [Fintype D'] [DecidableEq K] [DecidableEq D']
    (A : Matrix K N F) (e : N≃K⊕D') (i : W→D') (h : (pivotLeft A e).det≠0) :
    A*((rawKernelFrame A e).submatrix id i)=0 := by
  obtain ⟨_,hr⟩ := rawKernelFrame_exact A e h
  ext k w
  have hc : (rawKernelFrame A e).col (i w)∈(rawKernelFrame A e).mulVecLin.range := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self _)
  rw [hr] at hc
  have hz := LinearMap.mem_ker.mp hc
  change A.mulVec ((rawKernelFrame A e).col (i w))=0 at hz
  exact congrFun hz k

section ActualRep
variable {K E B A J D' : Type*}
variable [Fintype K] [DecidableEq K]
variable [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
variable [Fintype D] [Fintype D'] [DecidableEq D] [DecidableEq D']

/-- Physical marked completion from the *actual* full/secondary matrices;
the two sets of kernel columns are taken in those same owner coordinates. -/
def repPhysicalCompletion [Fintype B] (Y : Matrix B (K⊕E) R)
    (P₁ : Matrix A B R) (P₂ : Matrix J B R)
    (f₁ : (K⊕E)≃A⊕D) (f₂ : (K⊕E)≃J⊕D') (choose : W→D')
    (pack : (K⊕E)≃D⊕(W⊕Z)) (free : Matrix (K⊕E) Z R) :
    Matrix (K⊕E) (K⊕E) R :=
  completeColumns pack (rawKernelFrame (P₁*Y) f₁)
    ((rawKernelFrame (P₂*Y) f₂).submatrix id choose) free

/-- Source marked completion uses the same whole W and an actual subset
of its coefficient columns W', before clearing the exceptional Cauchy
denominator. There is no independent W' array. -/
def repSourceCompletion (basisW : Matrix K D R) (subW : W→D) (s : K→R) (t : R)
    (pack : (K⊕E)≃D⊕(W⊕Z)) (free : Matrix (K⊕E) Z R) :
    Matrix (K⊕E) (K⊕E) R :=
  completeColumns pack (sourceCoreOnly basisW)
    (sourceCoreOnly (sourceCauchyNum s t (basisW.submatrix id subW))) free

/-- Actual raw REP source chart: both target projections are kept fixed
through the same source basis change, the full kernel is exactly W,
and the exceptional secondary Cauchy transform of W' vanishes. The
only inputs to the two affine square completions are literal raw
matrices, slopes, W, and arbitrary residual columns. -/
theorem raw_rep_source_chart [Fintype B] [Fintype E] [DecidableEq E] [Fintype W]
    (Y : Matrix B (K⊕E) F) (P₁ : Matrix A B F) (P₂ : Matrix J B F)
    (f₁ : (K⊕E)≃A⊕D) (f₂ : (K⊕E)≃J⊕D') (choose : W→D')
    (basisW : Matrix K D F) (subW : W→D) (s : K→F) (t : F)
    (pack : (K⊕E)≃D⊕(W⊕Z)) (freeP freeS : Matrix (K⊕E) Z F)
    (h₁ : (pivotLeft (P₁*Y) f₁).det≠0) (h₂ : (pivotLeft (P₂*Y) f₂).det≠0)
    (hp : (repPhysicalCompletion Y P₁ P₂ f₁ f₂ choose pack freeP).det≠0)
    (hs : (repSourceCompletion basisW subW s t pack freeS).det≠0)
    (h₀ : ∀ i,s i≠t) :
    let Yn := Y*alignOwner (repPhysicalCompletion Y P₁ P₂ f₁ f₂ choose pack freeP)
      (repSourceCompletion basisW subW s t pack freeS)
    LinearMap.range Yn.mulVecLin=LinearMap.range Y.mulVecLin ∧
      LinearMap.range ((sourceCoreOnly basisW : Matrix (K⊕E) D F)).mulVecLin=
        LinearMap.ker (P₁*Yn).mulVecLin ∧
      (P₂*Yn)*(sourceCoreOnly (sourceCauchy s t (basisW.submatrix id subW)) :
        Matrix (K⊕E) W F)=0 := by
  let phys := repPhysicalCompletion Y P₁ P₂ f₁ f₂ choose pack freeP
  let src := repSourceCompletion basisW subW s t pack freeS
  let w₁ := pack.symm ∘ Sum.inl
  let w₂ := pack.symm ∘ Sum.inr ∘ Sum.inl
  have hP₁ : phys.submatrix id w₁=rawKernelFrame (P₁*Y) f₁ :=
    completeColumns_first pack _ _ _
  have hP₂ : phys.submatrix id w₂=(rawKernelFrame (P₂*Y) f₂).submatrix id choose :=
    completeColumns_second pack _ _ _
  have hS₁ : src.submatrix id w₁=sourceCoreOnly basisW := completeColumns_first pack _ _ _
  have hS₂ : src.submatrix id w₂=sourceCoreOnly (sourceCauchyNum s t (basisW.submatrix id subW)) :=
    completeColumns_second pack _ _ _
  refine one_actual_rep_cauchy_source Y P₁ P₂ phys src w₁ w₂ basisW (basisW.submatrix id subW)
    s t hp hs h₀ hS₁ hS₂ ?_ ?_
  · rw [hP₁]
    exact (rawKernelFrame_exact _ _ h₁).2
  · rw [hP₂]
    exact rawKernelFrame_selected_killed _ _ _ h₂

#print axioms completeColumns_map
#print axioms raw_rep_source_chart
end ActualRep
end
end RectangularH3.SmallWide.RepChart153
