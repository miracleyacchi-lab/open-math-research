import SixOneSourceSharedThird
import SixOneSourceOnlyRawMinor
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
noncomputable section
variable {G B L H C R T : Type*} [Fintype C] [DecidableEq C]

def sourceSharedSubst (g : G) (e : C ≃ R ⊕ T) (rem : R → H) (src : L → H) :
    MvPolynomial (SourceOnlyVar G B L T) ℂ →ₐ[ℂ]
      MvPolynomial (SourceSharedVar G B H C) ℂ :=
  aeval (Sum.elim (fun v => X (Sum.inl v))
    (fun z : L × T => sourceSharedThirdNumerator g e rem (src z.1) z.2))

theorem sourceSharedSubst_eval_eq (g : G) (e : C ≃ R ⊕ T) (rem : R → H) (src : L → H)
    (p : SourceSharedVar G B H C → ℂ) (f : MvPolynomial (SourceOnlyVar G B L T) ℂ) :
    eval p (sourceSharedSubst g e rem src f) =
    eval (Sum.elim (fun v => p (Sum.inl v))
      (fun z : L × T => eval p (sourceSharedThirdNumerator g e rem (src z.1) z.2))) f := by
  change (aeval p : MvPolynomial (SourceSharedVar G B H C) ℂ →ₐ[ℂ] ℂ)
    (sourceSharedSubst g e rem src f) =
    (aeval (Sum.elim (fun v => p (Sum.inl v))
      (fun z : L × T => eval p (sourceSharedThirdNumerator g e rem (src z.1) z.2))) :
        MvPolynomial (SourceOnlyVar G B L T) ℂ →ₐ[ℂ] ℂ) f
  rw [sourceSharedSubst, comp_aeval_apply]
  have he : (fun i => (aeval p : MvPolynomial (SourceSharedVar G B H C) ℂ →ₐ[ℂ] ℂ)
      (Sum.elim (fun v => X (Sum.inl v))
        (fun z : L × T => sourceSharedThirdNumerator g e rem (src z.1) z.2) i)) =
      Sum.elim (fun v => p (Sum.inl v))
        (fun z : L × T => eval p (sourceSharedThirdNumerator g e rem (src z.1) z.2)) := by
    funext q
    rcases q with v|⟨l,t⟩
    · simp
    · rfl
  rw [he]
end
end RectangularH3.FirstAxes.SixOne

namespace RectangularH3.FirstAxes.SixOne
open Function Matrix MvPolynomial
noncomputable section
variable {G B L C R T : Type*} [Fintype C] [DecidableEq C] [Fintype R]

theorem sourceSharedThird_identity_witness (g : G) (e : C ≃ R ⊕ T) (rem : R ↪ L)
    (x : G × B × B → ℂ) (Z : L → T → ℂ) :
    ∃ p : SourceSharedVar G B L C → ℂ,
      (∀ v, p (Sum.inl v) = x v) ∧
      (sourceSharedThirdFrame (B:=B) g e rem).map (eval p) = 1 ∧
      ∀ l, l ∉ Set.range rem → ∀ t, eval p (sourceSharedThirdNumerator (B:=B) g e rem l t) = Z l t := by
  classical
  let z (l : L) (i : C) : ℂ := if h : l ∈ Set.range rem
    then (if i = e.symm (Sum.inl (rem.toEquivRange.symm ⟨l,h⟩)) then 1 else 0)
    else (e i).elim (fun _ => 0) (Z l)
  let p : SourceSharedVar G B L C → ℂ := Sum.elim x
    (Sum.elim (fun q => z q.1 q.2) (fun q => if q.2.1 = q.2.2 then 1 else 0))
  have hz (r : R) (i : C) : z (rem r) i = if i = e.symm (Sum.inl r) then 1 else 0 := by
    have h : rem r ∈ Set.range rem := ⟨r,rfl⟩
    change (if h' : rem r ∈ Set.range rem
      then (if i = e.symm (Sum.inl (rem.toEquivRange.symm ⟨rem r,h'⟩)) then 1 else 0)
      else _) = _
    rw [dif_pos h]
    exact congrArg (fun u => if i = e.symm (Sum.inl u) then 1 else 0)
      (rem.toEquivRange.symm_apply_apply r)
  have hframe : (sourceSharedThirdFrame (B:=B) g e rem).map (eval p) = 1 := by
    ext i j
    simp only [sourceSharedThirdFrame,Matrix.map_apply,Matrix.of_apply]
    cases h : e j with
    | inl r =>
      simp only [Sum.elim_inl,eval_X]
      change z (rem r) i = (1 : Matrix C C ℂ) i j
      rw [hz,← h,e.symm_apply_apply,Matrix.one_apply]
    | inr t => simp only [Sum.elim_inr,eval_X,p,Matrix.one_apply]
  have hdet : eval p (sourceSharedThirdFrame (B:=B) g e rem).det = 1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hframe,Matrix.det_one]
  refine ⟨p,fun _ => rfl,hframe,?_⟩
  intro l hl t
  rw [sourceSharedThirdNumerator_readback g e rem p l t (hdet.trans_ne one_ne_zero),hdet,hframe,
    Matrix.inv_def,Matrix.det_one,Ring.inverse_one,one_smul,Matrix.adjugate_one,Matrix.one_mulVec,one_mul]
  change z l (e.symm (Sum.inr t)) = _
  simp only [z,dif_neg hl,e.apply_symm_apply,Sum.elim_inr]
end
end RectangularH3.FirstAxes.SixOne

namespace RectangularH3.FirstAxes.SixOne
open Function Matrix MvPolynomial
noncomputable section
variable {G B L H C R T : Type*} [Fintype C] [DecidableEq C] [Fintype R]

theorem sourceOnly_nonzero_in_common_physical_ring (g : G)
    (e : C ≃ R ⊕ T) (rem : R ↪ H) (src : L ↪ H)
    (hdisj : ∀ l, src l ∉ Set.range rem)
    (x : G × B × B → ℂ) (Z : L → T → ℂ)
    (f : MvPolynomial (SourceOnlyVar G B L T) ℂ)
    (hf : MvPolynomial.eval (Sum.elim x (fun z : L × T => Z z.1 z.2)) f ≠ 0) :
    sourceSharedSubst g e rem src f ≠ 0 := by
  classical
  let ZZ : H → T → ℂ := Function.extend src Z 0
  obtain ⟨p,hp,_,hz⟩ := sourceSharedThird_identity_witness g e rem x ZZ
  intro he
  have hv := congrArg (MvPolynomial.eval p) he
  rw [sourceSharedSubst_eval_eq,map_zero] at hv
  apply hf
  have hq : (Sum.elim (fun v => p (Sum.inl v))
      (fun z => MvPolynomial.eval p (sourceSharedThirdNumerator g e rem (src z.1) z.2))) =
      Sum.elim x (fun z : L × T => Z z.1 z.2) := by
    funext q
    rcases q with v|⟨l,t⟩
    · exact hp v
    · exact (hz (src l) (hdisj l) t).trans (congrFun (src.injective.extend_apply Z 0 l) t)
  rwa [hq] at hv
end
end RectangularH3.FirstAxes.SixOne
