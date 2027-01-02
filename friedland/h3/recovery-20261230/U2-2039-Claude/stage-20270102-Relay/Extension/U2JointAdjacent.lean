import U2JointStart
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Interpolate Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 35000
variable {a b k d m : ℕ} (u : Relay.Plan a)

open Module Submodule
theorem joint_adjacent (bd : ∀i,u.M i≤b)
    (cuts : ∀g i,u.reducedCuts g i (b-u.M g)) (x : u.Point) :
    ∃ m : Model u.merged b, full187 u.blk next59 x m.D := by
  let i := u.blk x
  let g := next59 i
  let k := b-u.M g
  have ne : i≠g := Ne.symm (u.distinct i).1
  obtain ⟨L,W,Y,S,hs,hi,he,hz,hf,hr,hq⟩ := u.match_main g i ne (cuts g i)
  have hf' (j : Fin (u.M g)) : u.blk (u.house g j)=g := rfl
  obtain ⟨P,lp,vals⟩ := add_rows g (u.patchMajor g L) W ((u.patch_eq g L W he).trans hi) he (u.house g) hf'
  have dim : finrank ℂ (Aux (u.M g) k) = finrank ℂ (Fin b → ℂ) := by
    simp only [Aux,finrank_prod,finrank_pi,Fintype.card_fin]
    exact Nat.add_sub_of_le (bd g)
  let e := LinearEquiv.ofFinrankEq _ _ dim
  let D : Matrix u.Point (Fin b) ℂ := Matrix.of (fun t => e (P t,Y t))
  refine ⟨⟨u.patchMajor g L,W,D,u.patch_fits g L hs,(u.patch_eq g L W he).trans hi,
    mapped_zero _ P Y lp ((u.patch_eq g L Y hf).trans hz)
      e.toLinearMap⟩,?_⟩
  let V := block190 u.blk D i ⊔ block190 u.blk D g
  change V=⊤
  let U := V.comap e.toLinearMap
  have atG (v : Fin (u.M g) → ℂ) : (v,(0 : Fin k → ℂ)) ∈ U := by
    have std (j : Fin (u.M g)) : (Pi.single j (1:ℂ), (0 : Fin k → ℂ)) ∈ U := by
      have zero : Y (u.house g j)=0 := funext (hf _ (hf' j))
      rw [←vals j,←zero]
      exact (le_sup_right : block190 u.blk D g ≤ V) (subset_span ⟨u.house g j,hf' j,rfl⟩)
    have total : (∑ j, v j • (Pi.single j (1:ℂ),(0:Fin k → ℂ))) = (v,0) := by
      apply Prod.ext
      · funext t; simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
      simp [Prod.snd_sum]
    rw [←total]
    exact U.sum_mem (fun j _ => U.smul_mem _ (std j))
  have atI (j : Fin k) : ((0 : Fin (u.M g) → ℂ), Pi.single j (1:ℂ)) ∈ U := by
    have row : (∑ y, S j y • ((0 : Fin (u.M g) → ℂ),Y y)) = (0,Pi.single j (1:ℂ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      funext l
      simpa [Prod.snd_sum,Finset.sum_apply,Matrix.mul_apply,Matrix.one_apply,Pi.single_apply,eq_comm]
        using congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => M j l) (hr ne)
    rw [←row]
    apply U.sum_mem
    intro y _
    by_cases hy : u.blk y=i
    · have c : (P y,Y y)∈U :=
        (le_sup_left : block190 u.blk D i ≤ V) (subset_span ⟨y,hy,rfl⟩)
      apply U.smul_mem
      simpa using U.sub_mem c (atG (P y))
    rw [hq y hy, zero_smul]
    exact U.zero_mem
  apply top_unique
  intro v _
  obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
  change (p,q)∈U
  have total : (∑ j, q j • ((0 : Fin (u.M g) → ℂ),Pi.single j (1:ℂ))) = (0,q) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    funext t; simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  have r := U.sum_mem (fun j (_ : j∈univ) => U.smul_mem (q j) (atI j))
  rw [total] at r
  simpa using U.add_mem (atG p) r

#print axioms joint_adjacent
end
end RectangularH3.U2Jan.Relay.Plan
