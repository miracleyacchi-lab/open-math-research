import PaperSmallKernelGuard72
import PaperRecordLine67
open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper RectangularH3.PaperArc65
section
variable {I J : Type*}
local notation "Y" => (I → ℂ)
local notation "Rows" => (Fin 6 → Y →ₗ[ℂ] Y)

noncomputable def actualRecord73 (A : Rows) (P : Y →ₗ[ℂ] (J → ℂ))
    (S : Fin 5 → Submodule ℂ Y) (m : Moves) (v : Fin 20 → Y)
    (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) : JointCoreIdx67 I J → ℂ :=
  Sum.elim (fun k => (coreAt67 A P S Δ (liveX m k.1) (v k.1)).1 k.2)
    (fun k => (coreAt67 A P S Δ (liveX m k.1) (v k.1)).2 k.2)

theorem actualRecord_affine73 (A : Rows) (P : Y →ₗ[ℂ] (J → ℂ))
    (S : Fin 5 → Submodule ℂ Y) (m : Moves) (v : Fin 20 → Y)
    (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) (t : ℂ) :
    actualRecord73 A P S m v (fun i => t • Δ i) = fun k =>
      actualRecord73 A P S m v (fun _ => 0) k +
        t * (actualRecord73 A P S m v Δ k - actualRecord73 A P S m v (fun _ => 0) k) := by
  funext k
  rcases k with k|k
  · simp only [actualRecord73,Sum.elim_inl,coreAt_affine71 A P S Δ,Prod.fst_add,
      Prod.smul_fst,Prod.fst_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  · simp only [actualRecord73,Sum.elim_inr,coreAt_affine71 A P S Δ,Prod.snd_add,
      Prod.smul_snd,Prod.snd_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

variable [Fintype I] [DecidableEq I]

theorem guarded_core_records73 (A : Rows) (P : Y →ₗ[ℂ] (J → ℂ)) (hP : Function.Surjective P)
    (S : Fin 5 → Submodule ℂ Y) (hS : (⨆ i,S i)=⊤)
    (m : Moves) (hm : SlotGood m) (seed : Fin 20 → Y) (hSeed : LinearIndependent ℂ seed)
    (hOrigin : ∀ Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i, (rowGuard72 A S Δ).eval 0 ≠ 0)
    (f : MvPolynomial (JointCoreIdx67 I J) ℂ) (hf : f ≠ 0) :
    ∃ (v : Fin 20 → Y) (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) (t : ℂ),
      LinearIndependent ℂ v ∧ (rowGuard72 A S Δ).eval t ≠ 0 ∧
      MvPolynomial.eval (actualRecord73 A P S m v (fun i => t • Δ i)) f ≠ 0 := by
  obtain ⟨z, ⟨v,hv,Δ,rfl⟩,hz⟩ := jointCore_dominant67 A P hP S hS m hm seed hSeed f hf
  obtain ⟨t,ht,hTest⟩ := record_line_keeps_guard67
    (actualRecord73 A P S m v (fun _ => 0)) (actualRecord73 A P S m v Δ) f hz
    (rowGuard72 A S Δ) (hOrigin Δ)
  refine ⟨v,Δ,t,hv,ht,?_⟩
  rwa [actualRecord_affine73]
end
#print axioms guarded_core_records73
end RectangularH3.Paper.SmallSeam
