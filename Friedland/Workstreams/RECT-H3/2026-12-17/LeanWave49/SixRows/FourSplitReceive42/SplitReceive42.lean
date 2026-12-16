import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import SplitReserve42
import SplitCut42
import LongerDonor37
import SplitErasure42

/-! The head is constrained by all the old A rows and by the d pivot
pairs of H. The s tail vectors have separate d+2 row detectors. One
last collection of n true matched H pairs must kill the whole space. -/
namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open Module
open Shape (Projection read test)
open Shape.Opposite (axis)
open Shape.Opposite.Asym (push)
open Shape.Opposite.Asym.Cascade.Split (Vec mark point pack keep_onto tail)
variable {K l g m J d s n r N D : ℕ} {P : Type*} [Fintype P]
variable (e : Fin s ⊕ Fin g ≃ Fin l)

def leaf (i : Fin s) : (Cell K l → ℂ) →ₗ[ℂ] Vec K :=
  LinearMap.pi fun p => LinearMap.proj (p,e (.inl i))

theorem leaf_eq (i : Fin s) (v : Cell K l → ℂ) :
    columns v (axis (e (.inl i)))=leaf e i v := by
  funext p
  change (∑ j : Fin l,axis (e (.inl i)) j * v (p,j))=v (p,e (.inl i))
  simp [axis]

def together (X : Submodule ℂ (Vec g →ₗ[ℂ] Vec K)) (T : Submodule ℂ (Vec K)) :
    Submodule ℂ (Cell K l → ℂ) :=
  X.comap (columns.comp (headCells e)) ⊓ ⨅ i : Fin s, T.comap (leaf e i)

private theorem split_rank {A H V : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (M : A →ₗ[ℂ] (H × (Fin s → V))) (hi : Function.Injective M) :
    finrank ℂ A≤finrank ℂ H+s*finrank ℂ V := by
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,Module.finrank_pi_fintype] at he
  simpa using he

set_option synthInstance.maxSize 2048 in
theorem together_bound (X : Submodule ℂ (Vec g →ₗ[ℂ] Vec K)) (T : Submodule ℂ (Vec K)) :
    finrank ℂ (together e X T)≤finrank ℂ X+s*finrank ℂ T := by
  let A := together e X T
  let C : A →ₗ[ℂ] X := ((columns.comp (headCells e)).comp A.subtype).codRestrict X
    (fun v => v.property.1)
  let D : A →ₗ[ℂ] (Fin s → T) := LinearMap.pi fun i =>
    ((leaf e i).comp A.subtype).codRestrict T (fun v => (Submodule.mem_iInf _).mp v.property.2 i)
  have hi : Function.Injective (C.prod D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    apply split_zero e
    · exact columns_zero (congrArg (fun p : X => p.val) (congrArg Prod.fst hv))
    · funext x
      exact congrFun (congrArg (fun p : T => p.val) (congrFun (congrArg Prod.snd hv) x.2)) x.1
  exact split_rank (A:=↥A) (H:=↥X) (V:=↥T) (s:=s) (C.prod D) hi

variable (t : Fin m → ℂ) (z : Fin m → Vec g) (y : Fin m → P → ℂ)
    (w : Fin J → Fin m → ℂ) (u : ℕ) (Q : Projection P K) (R₀ : Finset (Fin m))

def Impact (x : Fin d → P → ℂ) (a : Fin d → Vec l) (b : P → ℂ)
    (B : Fin n → P → ℂ) (Z : Fin n → Vec l) : Prop :=
  ∀ v∈less t (fun i => push e (z i)) y w u Q R₀,
    (∀ j i,test (a i) (fun p => read (x i) (Q j p)) v=0) →
    (∀ j i,test (axis (e (.inl i))) (fun p => read b (Q j p)) v=0) →
    (∀ i j,test (axis (e (.inl i))) (fun p => read (x j) (Q 0 p)) v=0) →
    (∀ j i,test (Z i) (fun p => read (B i) (Q j p)) v=0) → v=0

theorem impact (hr : 0<r) (t' : Fin r → ℂ) (Y : Fin r → P → ℂ)
    (hT : TwoProbe.Contact (Shape.Opposite.Erasure.arm (Q 0)) (Shape.Opposite.Erasure.arm (Q 1)) t' Y)
    (hs : Separates t z y w u Q) (hd : d+2≤K)
    (hg : 0<g) (hN : g≤N) (h₀ : K*g-(J+2)*m+J*R₀.card≤N+2*d)
    (hy : Shape.Opposite.Asym.Cascade.Protected y D Q) (hz : Spark e (D+1) z)
    (hn : l≤n+(D+1)) (h₁ : N+s*(K-d-2)≤2*n) :
    ∃ x : Fin d → P → ℂ, ∃ a b,∃ B : Fin n → P → ℂ,∃ Z,Impact e t z y w u Q R₀ x a b B Z := by
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let U := Shape.Opposite.Erasure.arm (Q 0)
  let W := Shape.Opposite.Erasure.arm (Q 1)
  let T := (less t z y w u Q R₀).map columns
  have hT' : finrank ℂ T≤N+2*d := (Submodule.finrank_map_le _ _).trans
    ((less_bound _ _ _ _ _ _ R₀ hs).trans h₀)
  obtain ⟨x,a,hx,hA⟩ := keep_onto hT (show d≤K by omega) T (by omega : 0<N)
    (by simpa [Vec] using hN) hT'
  obtain ⟨b,hB⟩ := tail hT hd x hx
  let X := T⊓LinearMap.ker (pack U W x a)
  let V := LinearMap.ker (mark U x)⊓LinearMap.ker (point U W b)
  let R := less t (fun i => push e (z i)) y w u Q R₀
  let F := (together e X V ⊓ R).map columns
  have hu : finrank ℂ (together e X V ⊓ R : Submodule ℂ (Cell K l → ℂ))≤
      finrank ℂ (together e X V) := Submodule.finrank_mono inf_le_left
  have hF : finrank ℂ F≤2*n := (Submodule.finrank_map_le _ _).trans
    (hu.trans ((together_bound e X V).trans ((Nat.add_le_add hA (Nat.mul_le_mul_left s hB)).trans h₁)))
  have h₃ (f) (hf : f∈F) (i) : U (f (push e (z i))) (y i)=0 := by
    obtain ⟨v,hv,rfl⟩ := hf
    have hu' := ((mem_less _ _ _ _ _ _ _ _).mp hv.2).1
    exact (measured _ _ _ _).trans (hu' 0 i)
  obtain ⟨B,Z,hZ⟩ := hT.labelled F hF (spark_drop hy hz hn F h₃)
  refine ⟨x,fun i => push e (a i),b,B,Z,?_⟩
  intro v hv hP hS hM hL
  apply columns_zero
  refine hZ (columns v) ⟨v,⟨?_,hv⟩,rfl⟩
    (fun i => ⟨(measured _ _ _ _).trans (hL 0 i),(measured _ _ _ _).trans (hL 1 i)⟩)
  refine ⟨?_,(Submodule.mem_iInf _).mpr (fun i => ?_)⟩
  · change columns (headCells e v)∈X
    refine ⟨⟨headCells e v,?_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    · change headCells e v ∈ less t z y w u Q R₀
      rw [mem_less] at hv ⊢
      exact ⟨fun j i => (push_test _ _ _ _).symm.trans (hv.1 j i),
        fun j i hi => (push_test _ _ _ _).symm.trans (hv.2 j i hi)⟩
    · funext i
      have h (j : Fin 2) : Shape.Opposite.Erasure.arm (Q j)
          (columns (headCells e v) (a i)) (x i)=0 :=
        (measured _ _ _ _).trans ((push_test _ _ _ _).symm.trans (hP j i))
      exact Prod.ext (h 0) (h 1)
  · change leaf e i v∈V
    rw [←leaf_eq]
    exact ⟨LinearMap.mem_ker.mpr (funext fun j => (measured _ _ _ _).trans (hM i j)),
      LinearMap.mem_ker.mpr (Prod.ext ((measured _ _ _ _).trans (hS 0 i))
        ((measured _ _ _ _).trans (hS 1 i)))⟩

#print axioms together_bound
#print axioms impact
end
end RectangularH3.Four.Bins.Flex.Order
