import PaperSmallCoreGuardSeed73
open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper
section
variable {J : Type*} {b a : ℕ}
local notation "Y" => (Fin b → ℂ)
local notation "Rows" => (Fin 6 → Y →ₗ[ℂ] Y)

theorem seeded_kernel_record73 (ha : 0 < a)
    (A : Rows) (h0 : LinearMap.toMatrix' (A 0)=1) (h1 : LinearMap.toMatrix' (A 1)=1)
    (hTail : ∀ i : Fin 4, LinearMap.toMatrix' (A i.succ.succ)=triSeed68 b ((i.val+1)*a) 2)
    (P : Y →ₗ[ℂ] (J → ℂ)) (hP : Function.Surjective P)
    (hA : ∀ y, P y=0 → A 0 y=A 1 y)
    (S : Fin 5 → Submodule ℂ Y) (hS : (⨆ i,S i)=⊤)
    (s m : Moves) (hm : SlotGood m)
    (hMove : ∀ j, evalPsi s (movedPoint j (m j))=0)
    (seed : Fin 20 → Y) (hSeed : LinearIndependent ℂ seed)
    (extra : Fin 10 → Y × (J → ℂ))
    (f : MvPolynomial (JointCoreIdx67 (Fin b) J) ℂ) (hf : f ≠ 0) :
    ∃ (v : Fin 20 → Y) (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) (t : ℂ)
        (C : SpaceC →ₗ[ℂ] (Y × (J → ℂ))),
      LinearIndependent ℂ v ∧
      MvPolynomial.eval (actualRecord73 A P S m v (fun i => t • Δ i)) f ≠ 0 ∧
      (∀ j, C ((liveBasis m).row (Sum.inr j))=extra j) ∧
      Function.Surjective (sewnMap (axisCoreMap67 A P S (fun j => t • Δ j)) C (evalPsi s)) ∧
      LinearMap.ker (sewnMap (axisCoreMap67 A P S (fun j => t • Δ j)) C (evalPsi s)) =
        Submodule.span ℂ {q | q ∈ LinearMap.ker
          (sewnMap (axisCoreMap67 A P S (fun j => t • Δ j)) C (evalPsi s)) ∧ IsSplitPure68 q} := by
  obtain ⟨v,Δ,t,hv,ht,hf'⟩ := guarded_core_records73 A P hP S hS m hm seed hSeed
    (fun Δ' => rowGuard_seed73 b a ha A h0 h1 hTail S Δ') f hf
  obtain ⟨C,he,hF,hK⟩ := guarded_whole_sewn_kernel72 A P S Δ t ht hP hA s m hm v hMove extra
  exact ⟨v,Δ,t,C,hv,hf',he,hF,hK⟩
end
#print axioms seeded_kernel_record73
end RectangularH3.Paper.SmallSeam
