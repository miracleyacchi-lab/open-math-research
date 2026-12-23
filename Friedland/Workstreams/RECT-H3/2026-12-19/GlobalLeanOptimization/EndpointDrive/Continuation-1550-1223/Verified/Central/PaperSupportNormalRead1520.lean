import PaperContactD1Lower1405
import SharedSpineActualMatrixCoordinatePivot
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap RectangularH3.SharedSpine.Literal

noncomputable section
variable {E I O H : Type} [Fintype E] [Fintype I] [Fintype O] [Fintype H] [DecidableEq H]

/-- The literal quotient movement in graph coordinates of the
same normalized physical support basis, with fixed label combos. -/
def paperNormalRead1520
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ)) (C : H→I→ℂ) (e : H→E) :
    paperGammaX1405 K Γ P →ₗ[ℂ] (E×H→ℂ) :=
  let X := paperGammaX1405 K Γ P
  let raw (z : E) (h : H) : X→ₗ[ℂ] ℂ :=
    (∑ i,C h i • ((LinearMap.proj z).comp ((K i).subtype)).comp (LinearMap.proj i)).comp X.subtype
  LinearMap.pi (fun zh=>raw zh.1 zh.2-
    ∑ j,paperSupport1405 K F (C j) zh.1 • raw (e j) zh.2)

omit [Fintype E] [Fintype O] [DecidableEq H] in
theorem paperNormalRead_apply1520
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ)) (C : H→I→ℂ) (e : H→E)
    (x : paperGammaX1405 K Γ P) (z : E) (h : H) :
    paperNormalRead1520 K Γ F P C e x (z,h)=paperSupport1405 K x.val (C h) z-
      ∑ j,paperSupport1405 K F (C j) z*paperSupport1405 K x.val (C h) (e j) := by
  simp [paperNormalRead1520,paperSupport1405,Fintype.linearCombination_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply]

omit [Fintype O] [DecidableEq H] in
/-- This graph read retains every true support movement. In particular
a D0-dimensional movement space gives D0 actual independent graph
coordinate directions, not just independent existential charts. -/
theorem paper_normal_read_rank1520
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ)) (FP : I→P) (hFP : ∀ i,(FP i).val=(F i).val)
    (C : H→I→ℂ) (e : H→E)
    (hA : LinearMap.range (Matrix.of (fun z h=>paperSupport1405 K F (C h) z)).mulVecLin=P)
    (mv : paperGammaX1405 K Γ P →ₗ[ℂ] paperContactMovement1405 P K FP)
    (hRead : ∀ x i,(mv x).val (FP i)=P.mkQ (x.val i).val) :
    finrank ℂ (LinearMap.range mv)≤
      finrank ℂ (LinearMap.range (paperNormalRead1520 K Γ F P C e)) := by
  classical
  let X := paperGammaX1405 K Γ P
  let A : Matrix E H ℂ := Matrix.of (fun z h=>paperSupport1405 K F (C h) z)
  let read := paperNormalRead1520 K Γ F P C e
  let u (h : H) : P := Fintype.linearCombination ℂ FP (C h)
  have hu (h : H) : (u h).val=A.col h := by
    funext z
    simp [u,A,paperSupport1405,Fintype.linearCombination_apply,hFP,Finset.sum_apply]
  have hus : Submodule.span ℂ (Set.range u)=⊤ := by
    apply Submodule.map_injective_of_injective (f:=P.subtype) (by exact Subtype.val_injective)
    rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_span]
    have h : P.subtype '' Set.range u=Set.range A.col := by
      ext z
      constructor
      · rintro ⟨y,⟨h,rfl⟩,rfl⟩
        exact ⟨h,(hu h).symm⟩
      · rintro ⟨h,rfl⟩
        exact ⟨u h,⟨h,rfl⟩,hu h⟩
    rw [h,←Matrix.range_mulVecLin]
    exact hA
  have hujet (x : X) (h : H) :
      (mv x).val (u h)=P.mkQ (paperSupport1405 K x.val (C h)) := by
    simp [u,Fintype.linearCombination_apply,paperSupport1405,map_sum,map_smul,hRead]
  have hle : LinearMap.ker read≤LinearMap.ker mv := by
    intro x hx
    have hz : read x=0 := LinearMap.mem_ker.mp hx
    have hP (h : H) : paperSupport1405 K x.val (C h)∈P := by
      have hm : paperSupport1405 K x.val (C h)∈LinearMap.range A.mulVecLin := by
        refine ⟨fun j=>paperSupport1405 K x.val (C h) (e j),?_⟩
        funext z
        have hz0 := congrFun hz (z,h)
        change paperNormalRead1520 K Γ F P C e x (z,h)=0 at hz0
        rw [paperNormalRead_apply1520,sub_eq_zero] at hz0
        exact hz0.symm
      change paperSupport1405 K x.val (C h) ∈ LinearMap.range (Matrix.of (fun z h=>paperSupport1405 K F (C h) z)).mulVecLin at hm
      rw [hA] at hm
      exact hm
    have he (h : H) : (mv x).val (u h)=0 := by
      rw [hujet]
      exact LinearMap.mem_ker.mp (show paperSupport1405 K x.val (C h)∈LinearMap.ker P.mkQ by
        simpa only [Submodule.ker_mkQ] using hP h)
    have hi : Submodule.span ℂ (Set.range u)≤LinearMap.ker (mv x).val := by
      rw [Submodule.span_le]
      rintro _ ⟨h,rfl⟩
      exact LinearMap.mem_ker.mpr (he h)
    rw [hus] at hi
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (mv x).val=0
    exact LinearMap.ker_eq_top.mp (top_le_iff.mp hi)
  have hn := Submodule.finrank_mono hle
  have hmv := LinearMap.finrank_range_add_finrank_ker
    (K:=ℂ) (V:=↥X) (V₂:=↥(paperContactMovement1405 P K FP)) mv
  have hr := LinearMap.finrank_range_add_finrank_ker
    (K:=ℂ) (V:=↥X) (V₂:=E×H→ℂ) read
  change finrank ℂ (LinearMap.ker read)≤finrank ℂ (LinearMap.ker mv) at hn
  change finrank ℂ (LinearMap.range mv)+finrank ℂ (LinearMap.ker mv)=finrank ℂ X at hmv
  change finrank ℂ (LinearMap.range read)+finrank ℂ (LinearMap.ker read)=finrank ℂ X at hr
  change finrank ℂ (LinearMap.range mv)≤finrank ℂ (LinearMap.range read)
  exact Nat.le_of_add_le_add_right (calc
    finrank ℂ (LinearMap.range mv)+finrank ℂ (LinearMap.ker read)
      ≤ finrank ℂ (LinearMap.range mv)+finrank ℂ (LinearMap.ker mv) :=
        Nat.add_le_add_left hn _
    _ = finrank ℂ (LinearMap.range read)+finrank ℂ (LinearMap.ker read) :=
      hmv.trans hr.symm)

/-- Pick actual independent coordinate rows from the graph movement
rank. The chosen D rows receive jointly arbitrary prescribed values. -/
theorem paper_normal_rows_surjective1520
    {V S D : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype S] [Fintype D]
    (N : V→ₗ[ℂ] (S→ℂ)) (hD : Fintype.card D≤finrank ℂ (LinearMap.range N)) :
    ∃ alpha : D→S, ∀ v : D→ℂ, ∃ x : V, ∀d,N x (alpha d)=v d := by
  classical
  let b := Module.finBasis ℂ V
  let A : Matrix S (Fin (finrank ℂ V)) ℂ := N.toMatrix b (Pi.basisFun ℂ S)
  let r := finrank ℂ (LinearMap.range N)
  have hr : A.rank=r := by
    rw [show A=N.toMatrix b (Pi.basisFun ℂ S) from rfl,Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ S) b,
      Matrix.toLin_toMatrix]
  obtain ⟨I',J',hJ',er,ec,hpivot⟩ := actual_matrix_rank_coordinate_pivot A r hr
  let B := A.submatrix (fun i=>er (.inl i)) (fun j=>ec (.inl j))
  let f : D↪Fin r := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hD))
  refine ⟨fun d=>er (.inl (f d)),?_⟩
  intro v
  let w := Function.extend f v (fun _=>0)
  have hinj : Function.Injective B.mulVec := Matrix.mulVec_injective_of_det_ne_zero hpivot
  have hsurj : Function.Surjective B.mulVec := by
    change Function.Surjective B.mulVecLin
    exact LinearMap.surjective_of_injective (f:=B.mulVecLin) hinj
  obtain ⟨u,hu⟩ := hsurj w
  let x : V := ∑ j : Fin r,u j • b (ec (.inl j))
  refine ⟨x,fun d=>?_⟩
  have hh : (B*ᵥu) (f d)=w (f d) := congrFun hu (f d)
  rw [show w (f d)=v d from f.injective.extend_apply v (fun _=>0) d] at hh
  have hA (i j) : A i j=N (b j) i := by
    simp [A,LinearMap.toMatrix_apply,Pi.basisFun_repr]
  change N (∑ j : Fin r,u j • b (ec (.inl j))) (er (.inl (f d)))=v d
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [←hh]
  change _=∑ j,A (er (.inl (f d))) (ec (.inl j))*u j
  simp_rw [hA,mul_comm]

#print axioms paperNormalRead_apply1520
#print axioms paper_normal_read_rank1520
#print axioms paper_normal_rows_surjective1520
end
end RectangularH3.PaperPencil
