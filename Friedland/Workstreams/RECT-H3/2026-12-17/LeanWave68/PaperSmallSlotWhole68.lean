import PaperSmallCoreSpan68
import PaperSlotSewnSpan68
import PaperSmallSlotDominance65
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
open Module RectangularH3.Paper
section
variable {Y V D J : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

def IsSplitPure68 (q : (Fin 6 → Y) × SpaceC) : Prop :=
  ∃ (x : Fin 6 → ℂ) (y : Y) (s : Fin 6 → ℂ), q = splitPure67 x y s

private theorem sewn_project68 (m : Moves) (v : Fin 20 → Y) :
    (fun i => (sewnProducts67 m v i).2) = (fun i => (liveBasis m).row (Sum.inl i)) := by
  funext i
  refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
  · intro a
    rw [sewnProducts67,Fin.addCases_left]
    change markedPoint a = (liveBasis m).row (Sum.inl (Fin.castAdd 20 a))
    rw [markedRow]
    funext k
    simp [liveBasis,Matrix.row]
  · intro j
    funext k
    simp only [sewnProducts67,liveBasis,Matrix.row,Fin.addCases_right]

theorem whole_sewn_pure_kernel68 [Fintype J]
    (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (h0 : Function.Bijective (A 0+slotInc67 S Δ 0)) (hP : Function.Surjective P)
    (hA : ∀ y, P y=0 → A 0 y=A 1 y)
    (b : Fin 4 → Basis J ℂ Y) (eig : Fin 4 → J → ℂ)
    (hE : ∀ i j,
      (A i.succ.succ+slotInc67 S Δ i.succ.succ) (b i j)-(A 1+slotInc67 S Δ 1) (b i j) =
        eig i j • (A 0+slotInc67 S Δ 0) (b i j))
    (s m : Moves) (hm : SlotGood m) (v : Fin 20 → Y)
    (hMark : ∀ a, evalPsi s (markedPoint a)=0)
    (hMove : ∀ j, evalPsi s (movedPoint j (m j))=0)
    (extra : Fin 10 → V × D) :
    ∃ C : SpaceC →ₗ[ℂ] (V × D),
      (∀ k, C ((liveBasis m).row (Sum.inr k)) = extra k) ∧
      Function.Surjective (sewnMap (axisCoreMap67 A P S Δ) C (evalPsi s)) ∧
      LinearMap.ker (sewnMap (axisCoreMap67 A P S Δ) C (evalPsi s)) =
        Submodule.span ℂ {q | q ∈ LinearMap.ker (sewnMap (axisCoreMap67 A P S Δ) C (evalPsi s))
          ∧ IsSplitPure68 q} := by
  obtain ⟨C,_,_,hExtra,hg⟩ := exists_sewn_slot_records67 A P S Δ m hm v (evalPsi s) hMark hMove extra
  let F := axisCoreMap67 A P S Δ
  let ψ := evalPsi s
  let W := Submodule.span ℂ {q | q ∈ LinearMap.ker (sewnMap F C ψ) ∧ IsSplitPure68 q}
  refine ⟨C,hExtra,
    sewn_surjective68 F C ψ (axisCoreMap_onto68 A P S Δ h0.2 hP) (evalPsi_surjective s),?_⟩
  have hproj : Submodule.span ℂ (Set.range (fun i => (sewnProducts67 m v i).2)) = LinearMap.ker ψ := by
    rw [sewn_project68]
    exact (liveCore_spans_kernel s m hm.1 hMark hMove).symm
  have hker := sewn_span_of_projection68 F C ψ (sewnProducts67 m v) hg hproj
  have hCore : LinearMap.ker F =
      Submodule.span ℂ {u | u ∈ LinearMap.ker F ∧ IsCorePure u} :=
    core_kernel_pure_span68 A P S Δ h0.1 hA b eig hE
  change LinearMap.ker (sewnMap F C ψ) = W
  apply le_antisymm
  · rw [hker]
    apply sup_le
    · apply Submodule.map_le_iff_le_comap.mpr
      rw [hCore]
      apply Submodule.span_le.mpr
      rintro u ⟨hu,x,y,hxy⟩
      change (u,(0 : SpaceC)) ∈ W
      apply Submodule.subset_span
      refine ⟨?_,x,y,0,?_⟩
      · have h : F u=0 := hu
        change (F u+C 0,ψ 0)=0
        simp [h]
      · rw [hxy]
        apply Prod.ext
        · rfl
        · funext k
          change (0 : ℂ)=x (scalarRow k)*0
          rw [mul_zero]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨hg i,sewnProducts_pure67 m v i⟩
  · exact Submodule.span_le.mpr (fun _ h => h.1)
end
#print axioms whole_sewn_pure_kernel68
end RectangularH3.Paper.SmallSeam
