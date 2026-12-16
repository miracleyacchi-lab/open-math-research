import PaperSmallSlotGuard65
import PaperSlotInterpolate67
import Mathlib.LinearAlgebra.DFinsupp
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam

def groupWeight67 (x : ℕ → ℂ) (i : Fin 5) : ℂ := alphaCoeff x (Fin.castSucc i)

private theorem groupWeight67_zero (x : ℕ → ℂ) : groupWeight67 x 0=x 0+x 1 := by
  rfl

private theorem groupWeight67_succ (x : ℕ → ℂ) (i : Fin 4) :
    groupWeight67 x i.succ=x ((i.val+1)+1) := by
  change (if i.val+1=0 then x 0+x 1 else
    if i.val+1<5 then x ((i.val+1)+1) else ∑ k : Fin 5,x (k.val+1))=_
  rw [if_neg (by omega),if_pos (by omega)]

section
variable {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V]

theorem grouped_sum67 (x : ℕ → ℂ) (u : Fin 5 → V) :
    (∑ i : Fin 6,x i.val • Fin.cases (u 0) u i) =
      ∑ i : Fin 5,groupWeight67 x i • u i := by
  calc
    _=x 0 • u 0+∑ i : Fin 5,x (i.val+1) • u i := by
      rw [Fin.sum_univ_succ]
      rfl
    _=(x 0+x 1) • u 0+∑ i : Fin 4,x ((i.val+1)+1) • u i.succ := by
      rw [Fin.sum_univ_succ (fun i : Fin 5 => x (i.val+1) • u i),add_smul,add_assoc]
      rfl
    _=_ := by
      rw [Fin.sum_univ_succ (fun i : Fin 5 => groupWeight67 x i • u i)]
      simp only [groupWeight67_zero,groupWeight67_succ]

def slotInc67 (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i) :
    Fin 6 → Y →ₗ[ℂ] V :=
  Fin.cases ((S 0).subtype.comp (Δ 0)) (fun i => (S i).subtype.comp (Δ i))

theorem slotInc67_zero (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i) :
    slotInc67 S Δ 0=slotInc67 S Δ 1 := rfl

theorem interpolate_grouped67 (S : Fin 5 → Submodule ℂ V)
    (hS : (⨆ i,S i)=⊤) (m : Moves) (hm : SlotGood m)
    {v : Fin 20 → Y} (hi : LinearIndependent ℂ v) (z : Fin 20 → V) :
    ∃ Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i,
      ∀ j, (∑ i : Fin 6,liveX m j i.val • slotInc67 S Δ i (v j))=z j := by
  classical
  have hx (j : Fin 20) : ∃ u : ∀ i : Fin 5,S i, (∑ i,(u i : V))=z j := by
    apply (Submodule.mem_iSup_finset_iff_exists_sum
      (s := (Finset.univ : Finset (Fin 5))) S (z j)).1
    simpa only [Finset.mem_univ,iSup_pos,hS] using
      (show z j ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
  choose u hu using hx
  have hΔ (i : Fin 5) : ∃ T : Y →ₗ[ℂ] S i,
      ∀ j,T (v j)=(groupWeight67 (liveX m j) i)⁻¹ • u j i :=
    RectangularH3.Paper.interpolate_independent hi _
  choose Δ hΔ using hΔ
  refine ⟨Δ,fun j => ?_⟩
  have he : (fun i : Fin 6 => slotInc67 S Δ i (v j)) =
      Fin.cases ((Δ 0 (v j) : S 0) : V) (fun i => (Δ i (v j) : V)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  calc
    _=∑ i : Fin 5,groupWeight67 (liveX m j) i • (Δ i (v j) : V) := by
      rw [← grouped_sum67]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (liveX m j i.val • ·) (congrFun he i)
    _=∑ i : Fin 5,(u j i : V) := by
      apply Finset.sum_congr rfl
      intro i _
      have hn : groupWeight67 (liveX m j) i ≠ 0 := hm.2 j (Fin.castSucc i)
      rw [hΔ i j,Submodule.coe_smul,smul_inv_smul₀ hn]
    _=z j := hu j

theorem prescribe_coreV67 (S : Fin 5 → Submodule ℂ V)
    (hS : (⨆ i,S i)=⊤) (m : Moves) (hm : SlotGood m)
    {v : Fin 20 → Y} (hi : LinearIndependent ℂ v)
    (A : Fin 6 → Y →ₗ[ℂ] V) (z : Fin 20 → V) :
    ∃ Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i,
      ∀ j, (∑ i : Fin 6,liveX m j i.val • (A i+slotInc67 S Δ i) (v j))=z j := by
  obtain ⟨Δ,hΔ⟩ := interpolate_grouped67 S hS m hm hi
    (fun j => z j-∑ i : Fin 6,liveX m j i.val • A i (v j))
  refine ⟨Δ,fun j => ?_⟩
  simp only [LinearMap.add_apply,smul_add,Finset.sum_add_distrib,hΔ]
  abel

end
#print axioms grouped_sum67
#print axioms slotInc67_zero
#print axioms prescribe_coreV67
end RectangularH3.Paper.SmallSeam
