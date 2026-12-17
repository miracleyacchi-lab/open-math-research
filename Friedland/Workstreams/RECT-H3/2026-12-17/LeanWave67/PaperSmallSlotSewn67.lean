import PaperSmallCoreJoint67
import PaperSmallSlotPure66
import PaperSmallSlotKernel66
import PaperSlotSewn67
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper

private theorem live_mark67 (m : Moves) (a : Fin 6) :
    (liveBasis m).row (Sum.inl (Fin.castAdd 20 a))=markedPoint a := by
  rw [markedRow]
  funext k
  simp [liveBasis,Matrix.row]
private theorem live_move67 (m : Moves) (j : Fin 20) :
    (liveBasis m).row (Sum.inl (Fin.natAdd 6 j))=movedPoint j (m j) := by
  funext k
  simp only [Matrix.row,liveBasis,Fin.addCases_right]

section
variable {Y V D : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

noncomputable def axisCoreMap67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i) :
    (Fin 6 → Y) →ₗ[ℂ] (V × D) :=
  ∑ i : Fin 6,(coreRow67 A P S Δ i).comp (LinearMap.proj i)

theorem axisCoreMap_apply67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i) (u : Fin 6 → Y) :
    axisCoreMap67 A P S Δ u=∑ i : Fin 6,coreRow67 A P S Δ i (u i) :=
  LinearMap.sum_apply Finset.univ (fun i => (coreRow67 A P S Δ i).comp (LinearMap.proj i)) u

theorem axisCoreMap_pure67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i) (x : ℕ → ℂ) (u : Y) :
    axisCoreMap67 A P S Δ (fun i => x i.val • u)=coreAt67 A P S Δ x u := by
  rw [axisCoreMap_apply67]
  change (∑ i : Fin 6,coreRow67 A P S Δ i (x i.val • u))=
    ∑ i : Fin 6,x i.val • coreRow67 A P S Δ i u
  exact Finset.sum_congr rfl (fun i _ => map_smul (coreRow67 A P S Δ i) _ _)

noncomputable def splitPure67 (x : Fin 6 → ℂ) (y : Y) (s : Fin 6 → ℂ) :
    (Fin 6 → Y) × SpaceC :=
  (fun i => x i • y,fun k => x (scalarRow k)*s (scalarCol k))

noncomputable def sewnProducts67 (m : Moves) (v : Fin 20 → Y) :
    Fin 26 → (Fin 6 → Y) × SpaceC :=
  fun k => Fin.addCases (m:=6) (n:=20) (motive:=fun _ => (Fin 6 → Y) × SpaceC)
    (fun a : Fin 6 => (0,markedPoint a))
    (fun j : Fin 20 => (-(fun i : Fin 6 => liveX m j i.val • v j),movedPoint j (m j))) k

theorem sewnProducts_pure67 (m : Moves) (v : Fin 20 → Y) (i : Fin 26) :
    ∃ (x : Fin 6 → ℂ) (y : Y) (s : Fin 6 → ℂ), sewnProducts67 m v i=splitPure67 x y s := by
  refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
  · intro a
    refine ⟨fun r => axisAt a r.val,0,fun r => axisAt a r.val,?_⟩
    rw [sewnProducts67,Fin.addCases_left]
    apply Prod.ext
    · funext k
      exact (smul_zero _).symm
    · funext k
      exact markedPoint_pure a k
  · intro j
    refine ⟨fun r => liveX m j r.val,-v j,
      fun r => coordY j r.val+dy (m j) r.val,?_⟩
    rw [sewnProducts67,Fin.addCases_right]
    apply Prod.ext
    · funext k
      exact (smul_neg _ _).symm
    · funext k
      exact movedPoint_pure j (m j) k

theorem sewnProducts_independent67 (m : Moves) (v : Fin 20 → Y) (hm : SlotGood m) :
    LinearIndependent ℂ (sewnProducts67 m v) := by
  apply LinearIndependent.of_comp (LinearMap.snd ℂ (Fin 6 → Y) SpaceC)
  have he : (LinearMap.snd ℂ (Fin 6 → Y) SpaceC ∘ sewnProducts67 m v) =
      (fun i : Fin 26 => (liveBasis m).row (Sum.inl i)) := by
    funext i
    refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
    · intro a
      rw [live_mark67]
      simp only [Function.comp_apply,sewnProducts67,Fin.addCases_left,LinearMap.snd_apply]
    · intro j
      rw [live_move67]
      simp only [Function.comp_apply,sewnProducts67,Fin.addCases_right,LinearMap.snd_apply]
  rw [he]
  exact liveCore_independent m hm.1

theorem exists_sewn_slot_records67 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (m : Moves) (hm : SlotGood m) (v : Fin 20 → Y) (ψ : SpaceC →ₗ[ℂ] SlotC)
    (hMark : ∀ a, ψ (markedPoint a)=0) (hMove : ∀ j, ψ (movedPoint j (m j))=0)
    (extra : Fin 10 → V × D) :
    ∃ C : SpaceC →ₗ[ℂ] (V × D),
      (∀ a, C (markedPoint a)=0) ∧
      (∀ j, C (movedPoint j (m j))=coreAt67 A P S Δ (liveX m j) (v j)) ∧
      (∀ k, C ((liveBasis m).row (Sum.inr k))=extra k) ∧
      ∀ i, sewnProducts67 m v i ∈ LinearMap.ker (sewnMap (axisCoreMap67 A P S Δ) C ψ) := by
  let values : JS → V × D := Sum.elim
    (fun i => Fin.addCases (m:=6) (n:=20) (motive:=fun _ => V × D)
      (fun _ : Fin 6 => 0) (fun j : Fin 20 => coreAt67 A P S Δ (liveX m j) (v j)) i) extra
  have hb : LinearIndependent ℂ (liveBasis m).row :=
    Matrix.linearIndependent_rows_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hm.1))
  obtain ⟨C,hC⟩ := interpolate_independent hb values
  have hCmark (a : Fin 6) : C (markedPoint a)=0 := by
    have h := hC (Sum.inl (Fin.castAdd 20 a))
    rw [live_mark67] at h
    simpa only [values,Sum.elim_inl,Fin.addCases_left] using h
  have hCmove (j : Fin 20) : C (movedPoint j (m j))=coreAt67 A P S Δ (liveX m j) (v j) := by
    have h := hC (Sum.inl (Fin.natAdd 6 j))
    rw [live_move67] at h
    simpa only [values,Sum.elim_inl,Fin.addCases_right] using h
  refine ⟨C,hCmark,hCmove,fun k => hC (Sum.inr k),fun i => ?_⟩
  refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
  · intro a
    have he : axisCoreMap67 A P S Δ (0 : Fin 6 → Y)=C (markedPoint a) :=
      (map_zero _).trans (hCmark a).symm
    simpa only [sewnProducts67,Fin.addCases_left,neg_zero] using
      sewn_radial (axisCoreMap67 A P S Δ) C ψ he (hMark a)
  · intro j
    have he : axisCoreMap67 A P S Δ (fun i => liveX m j i.val • v j)=C (movedPoint j (m j)) :=
      (axisCoreMap_pure67 A P S Δ (liveX m j) (v j)).trans (hCmove j).symm
    simpa only [sewnProducts67,Fin.addCases_right] using
      sewn_radial (axisCoreMap67 A P S Δ) C ψ he (hMove j)
end
#print axioms sewnProducts_pure67
#print axioms sewnProducts_independent67
#print axioms exists_sewn_slot_records67
end RectangularH3.Paper.SmallSeam
