import SixOneRawOwnerReframe
import SixOneRawOwnerPairNumerator
import SixOneActualAllExteriorNumerator
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
noncomputable section

theorem actualD1_reframe_physical_raw {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (g : Fin 6) (p : D1PhysicalVar k s U → ℂ)
    (hO : ∀ v, eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0)
    (Y : (v : Fin 6) → Module.Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
    (z : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ)
    (hz : ∀ l ∈ Set.range (actualD1RemovedEmbed k s g), ∀ c,
      z l c = p (Sum.inr (Sum.inl (l,c)))) :
    ∃ p' : D1PhysicalVar k s U → ℂ,
      (∀ v, eval (p' ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0) ∧
      (∀ v, rawOwnerProjection (p' ∘ Sum.inl) v (actualD1OwnerRow hk v) =
        rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v)) ∧
      (∀ v j, ((rawOwnerFrame v).map (eval (p' ∘ Sum.inl))).col
        (actualD1OwnerMarkPos hk (⟨v,j⟩ : ActualD1Label k s)) = (Y v j).val) ∧
      (∀ l c, p' (Sum.inr (Sum.inl (l,c))) = z l c) ∧
      (sourceSharedThirdFrame (B:=Fin (3*k+s)) g (actualD1ThirdFrameIndex hk hs hU g)
        (actualD1RemovedEmbed k s g)).map (eval p') =
        (sourceSharedThirdFrame (B:=Fin (3*k+s)) g (actualD1ThirdFrameIndex hk hs hU g)
          (actualD1RemovedEmbed k s g)).map (eval p) := by
  classical
  let x := p ∘ Sum.inl
  let Q := fun v => rawOwnerProjection x v (actualD1OwnerRow hk v)
  have hQ(v) : Surjective (Q v) := by
    let F := (rawOwnerFrame v).map (eval x)
    have hf : F.det ≠ 0 := by
      change ((rawOwnerFrame v).map (eval x)).det ≠ 0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hO v
    intro y
    let E := actualD1OwnerIndex (s:=s) hk v
    let yy (c : Fin (3*k+s)) := (E.symm c).elim y (fun _ => 0)
    refine ⟨F.mulVec yy,?_⟩
    funext i
    change F⁻¹.mulVec (F.mulVec yy) (E (Sum.inl i)) = _
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hf.isUnit,Matrix.one_mulVec]
    simp [yy]
  have hF (v) := rawOwner_reframe_same_quotient (actualD1OwnerIndex hk v) (Q v) (hQ v) (Y v)
  choose F hdet hFQ hFY using hF
  let x' (v : Fin 6 × Fin (3*k+s) × Fin (3*k+s)) := F v.1 v.2.1 v.2.2
  let p' : D1PhysicalVar k s U → ℂ :=
    Sum.elim x' (Sum.elim (fun q => z q.1 q.2) (fun q => p (Sum.inr (Sum.inr q))))
  have hread (v : Fin 6) : (rawOwnerFrame v).map (eval (p' ∘ Sum.inl)) = F v := by
    ext i j
    simp [rawOwnerFrame,p',x']
  refine ⟨p',?_,?_,?_,fun _ _ => rfl,?_⟩
  · intro v
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hread]
    exact hdet v
  · intro v
    rw [rawOwnerProjection,hread]
    exact hFQ v
  · intro v j
    rw [hread]
    exact hFY v j
  · ext c j
    simp only [sourceSharedThirdFrame, Matrix.map_apply, Matrix.of_apply]
    cases h : actualD1ThirdFrameIndex hk hs hU g j with
    | inl t =>
      simp only [Sum.elim_inl,eval_X]
      exact hz _ ⟨t,rfl⟩ c
    | inr t => simp only [Sum.elim_inr,eval_X,p']
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_reframe_physical_raw
