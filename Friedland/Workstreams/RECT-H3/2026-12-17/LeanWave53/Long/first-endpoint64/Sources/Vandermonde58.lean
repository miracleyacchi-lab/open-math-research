import CellChain58
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Each selected tangent leaves precisely one endpoint price per
chain. The inclusion needed for control is proved by explicit
elimination, not by estimating a local rank. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} (D : Chain58 a b r d n h)

def readY (i : Scalar n h) (t : Fin b) : Fin d → ℂ :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun v => beta58 i ^ v.2.val • atom52 v.1) (fun _ => 0))
    (D.B.symm t)

def K (i : Scalar n h) : Q58 b d →ₗ[ℂ] (Fin d → ℂ) :=
  (array58 (D.readY i)).coprod ((lam58 i * beta58 i ^ (h+1)) • LinearMap.id)

theorem K_y (i : Scalar n h) (t : Fin b) :
    D.K i (y58 d t)=D.readY i t := by
  change D.K i (atom52 t,0) = _
  simp [K,array_atom58]

theorem K_scalar (i u : Scalar n h) : D.K i (y58 d (D.scalar u))=0 := by
  simp [D.K_y,readY,scalar]
theorem K_spare (i : Scalar n h) (s : Fin D.s) : D.K i (y58 d (D.spare s))=0 := by
  simp [D.K_y,readY,spare]
theorem K_cell (i : Scalar n h) (l : Fin d) (j : Fin (h+2)) :
    D.K i (D.cy l j)=beta58 i ^ j.val • atom52 l := by
  simp [cy,D.K_y,readY,cell]
theorem K_end (i : Scalar n h) (l : Fin d) :
    D.K i (end58 b l)=(lam58 i * beta58 i ^ (h+1)) • atom52 l := by
  change D.K i (0,atom52 l) = _
  simp [K]

theorem K_B_early (i : Scalar n h) (g : Fin n) (l : Fin d) (j : Fin (h+1)) :
    D.K i (D.shiftB g l j.castSucc) =
      (beta58 i + theta58 g) • D.K i (D.cy l j.castSucc) := by
  rw [D.B_next,map_add,map_smul,D.K_cell,D.K_cell,Fin.val_castSucc,Fin.val_succ,
    pow_succ',add_smul,mul_smul,add_comm]

theorem K_p (i : Scalar n h) (v : Fin b → ℂ) :
    D.K i (D.Frow (atom52 (D.p i.1)) v) = lam58 i • D.K i (inY58 b d v) := by
  have he : (D.K i).comp (D.Frow (atom52 (D.p i.1))) =
      lam58 i • ((D.K i).comp (inY58 b d)) := by
    apply atom_ext58
    intro t
    change D.K i (D.F (dot58 (D.p i.1) t)) = lam58 i • D.K i (y58 d t)
    obtain ⟨v,rfl⟩ := D.B.surjective t
    rcases v with u|⟨l,j⟩|s
    · change D.K i (D.F (dot58 (D.row (.inl (.inl i.1))) (D.scalar u))) =
        lam58 i • D.K i (y58 d (D.scalar u))
      rw [D.F_scalar,map_smul,D.K_scalar,smul_zero,smul_zero]
    · change D.K i (D.F (dot58 (D.p i.1) (D.cell l j))) = lam58 i • D.K i (D.cy l j)
      rw [D.F_p]
      induction j using Fin.lastCases with
      | last => rw [D.B_last,D.K_end,D.K_cell,Fin.val_last,mul_smul]
      | cast j => exact D.K_B_early i _ _ _
    · change D.K i (D.F (dot58 (D.row (.inl (.inl i.1))) (D.spare s))) =
        lam58 i • D.K i (y58 d (D.spare s))
      rw [D.F_spare,map_zero,D.K_spare,smul_zero]
  exact LinearMap.congr_fun he v

theorem K_select (i : Scalar n h) (v : Fin b → ℂ) :
    D.K i (D.Frow (D.selectX i) v) = 0 := by
  rw [D.Frow_select,map_sub,map_smul,D.K_p,sub_self]

abbrev imageT (i : Scalar n h) := (D.T (D.selected i)).map D.F
abbrev eps (i : Scalar n h) := (D.imageT i).mkQ

theorem eps_select (i : Scalar n h) (t : Fin b) :
    D.eps i (D.F (dot58 (D.p i.1) t)) = lam58 i • D.eps i (y58 d t) := by
  have he : D.eps i (D.Frow (D.selectX i) (atom52 t)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem (D.selected_right i _))
  rw [D.Frow_select,map_sub,map_smul,sub_eq_zero] at he
  exact he

theorem eps_scalar (i u : Scalar n h) : D.eps i (y58 d (D.scalar u))=0 := by
  by_cases hu : u.1=i.1
  · by_cases hit : u=i
    · subst u
      rw [← D.F_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.mem_map_of_mem (D.selected_left i D.zero))
    have he := D.eps_select i (D.scalar u)
    have hh : D.F (dot58 (D.p i.1) (D.scalar u)) = lam58 u • y58 d (D.scalar u) := by
      rw [p,D.F_scalar]
      simp [mu,hu]
    rw [hh,map_smul] at he
    exact (smul_eq_zero.mp (show (lam58 u-lam58 i) • D.eps i (y58 d (D.scalar u))=0
      from by rw [sub_smul,he,sub_self])).resolve_left (lam_separate58 hu hit)
  have he := D.eps_select i (D.scalar u)
  have hh : D.F (dot58 (D.p i.1) (D.scalar u))=0 := by
    rw [p,D.F_scalar]
    simp [mu,Ne.symm hu]
  rw [hh,map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (lam_ne58 i)

theorem eps_spare (i : Scalar n h) (s : Fin D.s) : D.eps i (y58 d (D.spare s))=0 := by
  have he := D.eps_select i (D.spare s)
  rw [p,D.F_spare,map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (lam_ne58 i)

theorem eps_cell (i : Scalar n h) (l : Fin d) (j : Fin (h+2)) :
    D.eps i (D.cy l j) = beta58 i ^ j.val • D.eps i (D.cy l 0) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have he := D.eps_select i (D.cell l j.castSucc)
    rw [D.F_p,D.B_next,map_add,map_smul,lam58,add_smul] at he
    have hh : D.eps i (D.cy l j.succ) = beta58 i • D.eps i (D.cy l j.castSucc) :=
      add_left_cancel (he.trans (add_comm _ _))
    rw [hh,ih,Fin.val_succ,Fin.val_castSucc,pow_succ',mul_smul]

theorem eps_end (i : Scalar n h) (l : Fin d) :
    D.eps i (end58 b l)=(lam58 i * beta58 i ^ (h+1)) • D.eps i (D.cy l 0) := by
  have he := D.eps_select i (D.cell l (Fin.last (h+1)))
  rw [D.F_p,D.B_last] at he
  change _ = lam58 i • D.eps i (D.cy l (Fin.last (h+1))) at he
  rw [he,D.eps_cell,Fin.val_last,mul_smul]

theorem kernel_K (i : Scalar n h) : LinearMap.ker (D.K i) ≤ D.imageT i := by
  let G := array58 (fun l => D.eps i (D.cy l 0))
  have hG (l : Fin d) : G (atom52 l)=D.eps i (D.cy l 0) := array_atom58 _ _
  have he : D.eps i-G.comp (D.K i)=0 := by
    apply q_basis58
    · intro j
      rw [LinearMap.sub_apply,LinearMap.comp_apply]
      obtain ⟨v,rfl⟩ := D.B.surjective j
      rcases v with u|⟨l,t⟩|s
      · change D.eps i (y58 d (D.scalar u)) - G (D.K i (y58 d (D.scalar u)))=0
        rw [D.eps_scalar,D.K_scalar,map_zero,sub_self]
      · change D.eps i (D.cy l t) - G (D.K i (D.cy l t))=0
        rw [D.eps_cell,D.K_cell,map_smul,hG,sub_self]
      · change D.eps i (y58 d (D.spare s)) - G (D.K i (y58 d (D.spare s)))=0
        rw [D.eps_spare,D.K_spare,map_zero,sub_self]
    · intro l
      rw [LinearMap.sub_apply,LinearMap.comp_apply,D.eps_end,D.K_end,map_smul,hG,sub_self]
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero (D.imageT i)).mp
  change D.eps i x=0
  rw [sub_eq_zero.mp he,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]

#print axioms K_select
#print axioms kernel_K
end
end RectangularH3.FortyEight.Chain58

/-! Simultaneous interpolation inside each chain on at most h+1
positions. Crossing to another group requires exactly one extra slot. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h s : ℕ} (D : Chain58 a b r d n h)

abbrev read (i : Scalar n h) := (D.K i).comp (inY58 b d)
abbrev basisCell (l : Fin d) (j : Fin (h+2)) := atom52 (D.cell l j)

def stage (e : Fin s → Fin (h+2)) : Submodule ℂ (Fin b → ℂ) :=
  Submodule.span ℂ (Set.range (fun p : Fin d × Fin s => D.basisCell p.1 (e p.2)))

theorem stage_mem (e : Fin s → Fin (h+2)) (l : Fin d) (j : Fin s) :
    D.basisCell l (e j) ∈ D.stage e :=
  Submodule.subset_span (Set.mem_range_self (l,j))

theorem stage_property (e : Fin s → Fin (h+2)) (S : Submodule ℂ (Fin b → ℂ))
    (hS : ∀ l j, D.basisCell l (e j) ∈ S) : D.stage e ≤ S :=
  Submodule.span_le.mpr (by rintro _ ⟨⟨l,j⟩,rfl⟩;exact hS l j)

abbrev early := D.stage (fun j : Fin h => j.castSucc.castSucc)
abbrev wide := D.stage (fun j : Fin (h+1) => j.castSucc)
theorem early_wide : D.early ≤ D.wide :=
  D.stage_property _ _ (fun l j => D.stage_mem _ l j.castSucc)

theorem read_cell (i : Scalar n h) (l : Fin d) (j : Fin (h+2)) :
    D.read i (D.basisCell l j) = beta58 i ^ j.val • atom52 l := D.K_cell _ _ _

theorem interpolate (e : Fin s → Fin (h+2)) (he : ∀ j, (e j).val=j.val)
    (u : Fin s → Scalar n h) (hi : Function.Injective u) (Y : Fin s → Fin d → ℂ) :
    ∃ v ∈ D.stage e, ∀ i, D.read (u i) v=Y i := by
  let M := Matrix.vandermonde (beta58 ∘ u)
  have hd : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (beta_inj58.comp hi)
  have hs : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  choose W hW using fun l : Fin d => hs (fun i => Y i l)
  refine ⟨∑ j, ∑ l, W l j • D.basisCell l (e j),?_,?_⟩
  · exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (D.stage_mem e l j)
  intro i
  funext l
  have hh : (∑ j : Fin s, beta58 (u i)^j.val * W l j) = Y i l :=
    congrFun (hW l) i
  simp only [map_sum,map_smul,D.read_cell,he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← hh]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single l]
  · simp [atom52,mul_comm]
  · intro u _ hu
    simp [atom52,Ne.symm hu]
  · simp

theorem interpolate_group (g : Fin n) (Y : Fin h → Fin d → ℂ) :
    ∃ v ∈ D.early, ∀ t, D.read (g,t) v=Y t :=
  D.interpolate (fun j : Fin h => j.castSucc.castSucc) (fun _ => rfl) (fun t => (g,t)) (fun _ _ h => congrArg Prod.snd h) Y

theorem interpolate_other (i : Scalar n h) (g : Fin n) (hg : g≠i.1)
    (v : Fin d → ℂ) (Y : Fin h → Fin d → ℂ) :
    ∃ w ∈ D.wide, D.read i w=v ∧ ∀ t, D.read (g,t) w=Y t := by
  let t : Fin (h+1) → Scalar n h := Fin.cons i (fun j => (g,j))
  have ht : Function.Injective t := by
    intro j k h
    cases j using Fin.cases <;> cases k using Fin.cases
    · rfl
    · simp only [t,Fin.cons_zero,Fin.cons_succ] at h
      exact (hg (congrArg Prod.fst h.symm)).elim
    · simp only [t,Fin.cons_zero,Fin.cons_succ] at h
      exact (hg (congrArg Prod.fst h)).elim
    · simp only [t,Fin.cons_succ] at h
      exact congrArg Fin.succ (congrArg Prod.snd h)
  obtain ⟨w,hm,hw⟩ := D.interpolate (fun j => j.castSucc) (fun _ => rfl) t ht
    (Fin.cons v Y)
  refine ⟨w,hm,?_,fun j => ?_⟩
  · simpa [t] using hw 0
  · simpa [t] using hw j.succ

theorem wide_B (i : Scalar n h) (g : Fin n) {v : Fin b → ℂ} (hv : v ∈ D.wide) :
    D.K i (D.Frow (atom52 (D.p g)) v) = (beta58 i + theta58 g) • D.read i v := by
  let T := (D.K i).comp (D.Frow (atom52 (D.p g))) -
    (beta58 i + theta58 g) • D.read i
  have H : D.wide ≤ LinearMap.ker T := by
    apply D.stage_property
    intro l j
    change D.K i (D.F (dot58 (D.p g) (D.cell l j.castSucc))) -
      (beta58 i + theta58 g) • D.K i (D.cy l j.castSucc) = 0
    rw [D.F_p,D.K_B_early,sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (H hv))

#print axioms interpolate
#print axioms interpolate_other
#print axioms wide_B
end
end RectangularH3.FortyEight.Chain58
