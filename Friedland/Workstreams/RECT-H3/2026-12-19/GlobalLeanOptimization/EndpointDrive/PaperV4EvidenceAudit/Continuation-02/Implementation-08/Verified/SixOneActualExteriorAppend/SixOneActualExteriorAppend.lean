import SixOneActualThirdCoords
import SixOneActualRemovedHthird
import SixOneOrderedFree
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators
noncomputable section

theorem removedThird_update_exterior {A C L : Type*} [DecidableEq L]
    (R : A → Set L) (z : L → C → ℂ) (g : A) (l : L) (hl : l ∉ R g) (v : C → ℂ) :
    SixOneThirdRemoved.removed R (Function.update z l v) g =
      SixOneThirdRemoved.removed R z g := by
  unfold SixOneThirdRemoved.removed
  congr 1
  apply Set.image_congr
  intro j hj
  exact Function.update_of_ne (show j ≠ l from by intro h; subst j; exact hl hj) _ _

theorem physicalOrdinaryExteriorAppend
    {A B C T : Type*} [DecidableEq A] [DecidableEq B] {L K : A → Type*}
    [DecidableEq (Sigma L)] [∀ g,Fintype (K g)] [Fintype T] {m : ℕ}
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (R : A → Set (Sigma L)) (g : A) (l : Sigma L) (hl : l ∉ R g)
    (third : ((C → ℂ) ⧸ SixOneThirdRemoved.removed R z g) ≃ₗ[ℂ] (T → ℂ))
    (used : Fin m → LinearMap.ker (Q l.1)) (hi : LinearIndependent ℂ used)
    (hu : Submodule.span ℂ (Set.range used) ≠ ⊤)
    (hQ : Function.Surjective ((Q g).domRestrict (LinearMap.ker (Q l.1))))
    (W : Submodule ℂ (K g × T → ℂ)) (hW : W ≠ ⊤) :
    ∃ (next : Fin (m+1) → LinearMap.ker (Q l.1)) (v : C → ℂ),
      (∀ i : Fin m, next i.castSucc = used i) ∧ LinearIndependent ℂ next ∧
      let y' := Function.update y l (next (Fin.last m)).val
      let z' := Function.update z l v
      (fun p : K g × T =>
        third ((SixOneThirdRemoved.removed R z g).mkQ (fun c =>
          (actualSixOneO Q y' z').col (Sum.inl (l,g)) ⟨g,(p.1,c)⟩)) p.2) ∉ W ∧
        SixOneThirdRemoved.removed R z' g = SixOneThirdRemoved.removed R z g := by
  let q := third.toLinearMap.comp (SixOneThirdRemoved.removed R z g).mkQ
  have hq : Function.Surjective q := third.surjective.comp (SixOneThirdRemoved.removed R z g).mkQ_surjective
  obtain ⟨next,v,hfixed,hli,hw⟩ := SixOneOrderedFree.actualOrderedAppend
    (LinearMap.ker (Q l.1)) (Q g) q hQ hq used hi hu W hW
  refine ⟨next,v,hfixed,hli,?_,removedThird_update_exterior R z g l hl v⟩
  suffices he : (fun p : K g × T =>
        third ((SixOneThirdRemoved.removed R z g).mkQ (fun c =>
          (actualSixOneO Q (Function.update y l (next (Fin.last m)).val)
            (Function.update z l v)).col (Sum.inl (l,g)) ⟨g,(p.1,c)⟩)) p.2) =
      (fun p : K g × T => Q g (next (Fin.last m)).val p.1 * q v p.2) by
    simpa only [he] using hw
  funext p
  have hcol : (fun c : C => (actualSixOneO Q
    (Function.update y l (next (Fin.last m)).val) (Function.update z l v)).col (Sum.inl (l,g))
      ⟨g,(p.1,c)⟩) = Q g (next (Fin.last m)).val p.1 • v := by
    funext c
    change (if g=g then Q g (Function.update y l (next (Fin.last m)).val l) p.1 *
      Function.update z l v l c else 0) = _
    simp
  simp only [hcol,map_smul,Pi.smul_apply,smul_eq_mul]
  rfl
end
end RectangularH3.FirstAxes.SixOne
