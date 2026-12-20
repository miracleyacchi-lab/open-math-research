import SixOneActualExteriorPartition
import SixOneActualExteriorThirdLift
import SixOneActualD1SourceBudget
import SixOneCommonOwnerChart
import SixOneLocalReceiverFreeWithDonorOnto
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function
noncomputable section

theorem actualD1_complete_all_exterior {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool)
    (Q : (v : Fin 6) → (Fin (3*k+s) → ℂ) →ₗ[ℂ] (Fin (d1ActualK k s v) → ℂ))
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ (LinearMap.ker (Q v)))
    (z : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ)
    (frame : let g := d1ActualPacketTarget (i,side)
      ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed
        (fun v => Set.range (actualD1RemovedEmbed k s v)) z g) ≃ₗ[ℂ]
          (Fin (d1ActualThirdWidth U g) → ℂ))
    {J : Type} [Fintype J]
    (M : let g := d1ActualPacketTarget (i,side)
      Matrix (Fin (d1ActualK k s g) × Fin (d1ActualThirdWidth U g)) J ℂ)
    (hOnto : let g := d1ActualPacketTarget (i,side)
      ∀ d : ActualD1OtherDonor g (actualD1EvenOwner i),
        Surjective ((Q g).domRestrict (LinearMap.ker (Q d.val))))
    (hRank : let g := d1ActualPacketTarget (i,side)
      let u := actualD1EvenOwner i
      min (d1ActualK k s g*d1ActualThirdWidth U g)
        (d1ActualM k s u+d1ActualInCount k s g) ≤ finrank ℂ (LinearMap.range M.mulVecLin)) :
    let g := d1ActualPacketTarget (i,side)
    let u := actualD1EvenOwner i
    let R := fun v => Set.range (actualD1RemovedEmbed k s v)
    let original := actualD1ExteriorOtherEmbed k s g u
    ∃ (Y' : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ (LinearMap.ker (Q v)))
      (z' : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ),
      Y' u = Y u ∧ (∀ l, l ∉ Set.range original → z' l=z l) ∧
      SixOneThirdRemoved.removed R z' g = SixOneThirdRemoved.removed R z g ∧
      Surjective (Matrix.fromCols M (Matrix.of fun p j =>
        Q g (Y' j.1.val j.2).val p.1 *
        frame ((SixOneThirdRemoved.removed R z g).mkQ (z' (original j))) p.2)).mulVec := by
  classical
  dsimp only
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let K := Fin (d1ActualK k s g)
  let T := Fin (d1ActualThirdWidth U g)
  let D := ActualD1OtherDonor g u
  let F := ActualD1ExteriorOther k s g u
  let orig := actualD1ExteriorOtherEmbed k s g u
  let R := fun v => Set.range (actualD1RemovedEmbed k s v)
  let labels (d : D) : Fin (d1ActualM k s d.val) ↪ F :=
    { toFun := fun j => (⟨d,j⟩ : F)
      inj' := by
        intro j j' he
        exact eq_of_heq (Sigma.mk.inj_iff.mp he).2 }
  let _ : Nonempty K := ⟨⟨0,by
    unfold d1ActualK d1EvenK
    split_ifs <;> omega⟩⟩
  have hcap (d : D) : Fintype.card K ≤ Fintype.card (Fin (d1ActualM k s d.val)) := by
    simpa only [K,Fintype.card_fin] using d1ActualExterior_capacity (s:=s) hk d.val g
  have hbud : finrank ℂ (K × T → ℂ) ≤
      finrank ℂ (LinearMap.range M.mulVecLin) + Fintype.card F := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod]
    simp only [K,T,Fintype.card_fin]
    have hc : Fintype.card F = d1ActualExteriorCount k s g-d1ActualM k s u :=
      actualD1ExteriorOther_card hk hs i side
    exact (d1ActualReceiverSourceBudget hk hs hU g u).trans (by rw [hc]; exact Nat.add_le_add_right hRank _)
  obtain ⟨y,w,hw,hy⟩ := local_receiver_free_with_donor_onto M labels hcap hbud
  have hB (d : D) : ∃ b : Basis (Fin (d1ActualM k s d.val)) ℂ (LinearMap.ker (Q d.val)),
      ∀ j, Q g (b j).val = y ⟨d,j⟩ := by
    have he : LinearMap.range (Matrix.of fun (i : K) j => y (labels d j) i).mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (hy d)
    rw [Matrix.range_mulVecLin] at he
    exact SixOneCommonOwnerChart.fixed_onto_realizes_projected_ordered_basis
      ((Q g).domRestrict (LinearMap.ker (Q d.val))) (hOnto d) (Y d.val) (fun j => y ⟨d,j⟩) he
  choose B hB using hB
  let Y' (v : Fin 6) : Basis (Fin (d1ActualM k s v)) ℂ (LinearMap.ker (Q v)) :=
    if h : v ≠ u ∧ v ≠ g ∧ v+1 ≠ g ∧ v+2 ≠ g then B ⟨v,h⟩ else Y v
  have hsour : Y' u = Y u := by simp [Y']
  have hY' (j : F) : Q g (Y' j.1.val j.2).val = y j := by
    simpa only [Y',dif_pos j.1.property] using hB j.1 j.2
  obtain ⟨z',hout,hz,hrem⟩ := lift_literal_exterior_third_marks R z g orig
    (actualD1ExteriorOther_not_removed k s g u) frame w
  refine ⟨Y',z',hsour,hout,hrem,?_⟩
  have hmat : (Matrix.of fun (p : K × T) (j : F) =>
        Q g (Y' j.1.val j.2).val p.1 *
          frame ((SixOneThirdRemoved.removed R z g).mkQ (z' (orig j))) p.2) =
      Matrix.of (fun p j => y j p.1 * w j p.2) := by
    ext p j
    simp only [Matrix.of_apply,hY',hz]
  rw [hmat]
  exact hw
end
end RectangularH3.FirstAxes.SixOne
