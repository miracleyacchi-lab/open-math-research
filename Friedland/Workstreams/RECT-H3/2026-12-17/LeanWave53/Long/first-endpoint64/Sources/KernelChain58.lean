import CellChain58

/-! No kernel independence assumption. Eliminate the private rows,
then the adjacent rows, then identify the last p cells. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} (D : Chain58 a b r d n h)
abbrev pi58 := D.Z.mkQ

theorem pi_rad (v : Labels n h d D.m D.s D.base) :
    D.pi58 (outer52 (D.rowsAt v) (D.colsAt v))=0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (D.radial_cell v)

theorem pi_scalar (i : Scalar n h) (t : Rows n D.m) :
    D.pi58 (dot58 (D.row t) (D.scalar i)) =
      D.mu i t • D.pi58 (dot58 D.zero (D.scalar i)) := by
  have he : D.pi58 (outer52 (D.scalarX i t) (atom52 (D.scalar i)))=0 :=
    D.pi_rad (.inl (i,t))
  rw [scalarX,outer_sub58,outer_scale58,map_sub,map_smul,sub_eq_zero] at he
  exact he

theorem pi_private (g : Fin n) (l : Fin d) (j : Fin (h+2)) :
    D.pi58 (dot58 (D.q g) (D.cell l j)) =
      (j.val : ℂ) • D.pi58 (dot58 D.zero (D.cell l j))
      + (j.val : ℂ) • D.pi58 (outer52 (D.shifted g) (atom52 (D.cell l j))) := by
  have he : D.pi58 (outer52 (D.privateX g j) (atom52 (D.cell l j)))=0 :=
    D.pi_rad (.inr (.inl ((g,l),.inl j)))
  rw [privateX,outer_sub58,outer_sub58,outer_scale58,outer_scale58,map_sub,map_sub,
    map_smul,map_smul,sub_eq_zero,sub_eq_iff_eq_add] at he
  exact he.trans (add_comm _ _)

theorem pi_next (g : Fin n) (l : Fin d) (j : Fin (h+1)) :
    D.pi58 (dot58 (D.p g) (D.cell l j.castSucc)) =
      theta58 g • D.pi58 (dot58 D.zero (D.cell l j.castSucc))
      + D.pi58 (dot58 D.zero (D.cell l j.succ)) := by
  have he : D.pi58 (outer52 (D.jointX g j)
      (atom52 (D.cell l j.castSucc)+atom52 (D.cell l j.succ)))=0 :=
    D.pi_rad (.inr (.inl ((g,l),.inr j)))
  have hm (u : Fin (h+2)) :
      D.pi58 (outer52 (D.jointX g j) (atom52 (D.cell l u))) =
        ((u.val : ℂ) • D.pi58 (dot58 D.zero (D.cell l u)) +
         (u.val : ℂ) • D.pi58 (outer52 (D.shifted g) (atom52 (D.cell l u)))) -
         (j.val : ℂ) • D.pi58 (dot58 D.zero (D.cell l u)) -
         ((j.val : ℂ)+1) • D.pi58 (outer52 (D.shifted g) (atom52 (D.cell l u))) := by
    rw [jointX,outer_sub58,outer_sub58,outer_scale58,outer_scale58,map_sub,map_sub,
      map_smul,map_smul]
    exact congrArg (fun x => x - (j.val : ℂ) • D.pi58 (dot58 D.zero (D.cell l u))
      - ((j.val : ℂ)+1) • D.pi58 (outer52 (D.shifted g) (atom52 (D.cell l u))))
      (D.pi_private g l u)
  rw [map_add,map_add,hm,hm] at he
  simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_smul,one_smul] at he
  have h₀ : D.pi58 (outer52 (D.shifted g) (atom52 (D.cell l j.castSucc))) =
      D.pi58 (dot58 D.zero (D.cell l j.succ)) := by
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (congrArg Neg.neg he |>.trans neg_zero)
    abel
  rw [shifted,outer_sub58,outer_scale58,map_sub,map_smul,sub_eq_iff_eq_add] at h₀
  exact h₀.trans (add_comm _ _)

theorem pi_glue (g : Fin n) (l : Fin d) :
    D.pi58 (dot58 (D.p g) (D.cell l (Fin.last (h+1)))) =
    D.pi58 (dot58 (D.p D.base) (D.cell l (Fin.last (h+1)))) := by
  by_cases hg : g=D.base
  · rw [hg]
  have he : D.pi58 (outer52 (D.glueX g) (atom52 (D.cell l (Fin.last (h+1)))))=0 :=
    D.pi_rad (.inr (.inr (.inl (⟨g,hg⟩,l))))
  rw [glueX,outer_sub58,map_sub,sub_eq_zero] at he
  exact he

def back : Q58 b d →ₗ[ℂ] (Pair31 a b ⧸ D.Z) :=
  (array58 (fun j => D.pi58 (dot58 D.zero j))).coprod
    (array58 (fun l => D.pi58 (dot58 (D.p D.base) (D.cell l (Fin.last (h+1))))))

theorem back_y (j : Fin b) : D.back (y58 d j)=D.pi58 (dot58 D.zero j) := by
  change D.back (atom52 j,0)=_
  simp [back,array_atom58]
theorem back_d (l : Fin d) :
    D.back (end58 b l)=D.pi58 (dot58 (D.p D.base) (D.cell l (Fin.last (h+1)))) := by
  change D.back (0,atom52 l)=_
  simp [back,array_atom58]

theorem back_B (g : Fin n) (l : Fin d) (j : Fin (h+2)) :
    D.back (D.shiftB g l j) = D.pi58 (dot58 (D.p g) (D.cell l j)) := by
  induction j using Fin.lastCases with
  | last => rw [D.B_last,D.back_d,D.pi_glue g]
  | cast j =>
    rw [D.B_next,map_add,map_smul,cy,cy,D.back_y,D.back_y,D.pi_next]

theorem back_C (g : Fin n) (l : Fin d) (j : Fin (h+2)) :
    D.back (D.C g l j) = D.pi58 (dot58 (D.q g) (D.cell l j)) := by
  rw [C,map_add,map_smul,map_smul,map_sub,map_smul,D.back_B,cy,D.back_y,D.pi_private,
    shifted,outer_sub58,outer_scale58,map_sub,map_smul]

theorem back_F : D.back.comp D.F = D.pi58 := by
  apply dots_ext58
  intro i j
  rw [LinearMap.comp_apply]
  obtain ⟨t,rfl⟩ := D.A.surjective i
  rcases t with _|t
  · exact (congrArg D.back (D.F_zero j)).trans (D.back_y j)
  obtain ⟨v,rfl⟩ := D.B.surjective j
  rcases v with i|⟨l,j⟩|s
  · change D.back (D.F (dot58 (D.row t) (D.scalar i)))=_
    rw [D.F_scalar,map_smul,D.back_y]
    exact (D.pi_scalar i t).symm
  · rcases t with (g|g)|u
    · exact (congrArg D.back (D.F_p g l j)).trans (D.back_B g l j)
    · exact (congrArg D.back (D.F_q g l j)).trans (D.back_C g l j)
    · change D.back (D.F (dot58 (D.aux u) (D.cell l j)))=_
      rw [D.F_aux,map_zero]
      exact (D.pi_rad (.inr (.inr (.inr (.inr (u,l,j)))))).symm
  · change D.back (D.F (dot58 (D.row t) (D.spare s)))=_
    rw [D.F_spare,map_zero]
    exact (D.pi_rad (.inr (.inr (.inr (.inl (s,t)))))).symm

theorem kernel_F : LinearMap.ker D.F ≤ D.Z := by
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero D.Z).mp
  change D.pi58 x=0
  rw [← D.back_F,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]

#print axioms pi_next
#print axioms back_F
#print axioms kernel_F
end
end RectangularH3.FortyEight.Chain58
