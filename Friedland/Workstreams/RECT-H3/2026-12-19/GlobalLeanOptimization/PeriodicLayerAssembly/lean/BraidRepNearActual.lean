import BraidRepLegal
import BraidNearRealize
import BraidCoordinateQuotient

open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split153
open BraidRep25Audit BraidRepLegalAudit BraidCoordinateQuotientAudit
open BraidConcreteAudit BraidValidityAudit BraidNearAudit BraidNearFrameAudit BraidNearRealizeAudit

namespace BraidRepNearActualAudit
set_option maxRecDepth 2000
set_option maxHeartbeats 500000
noncomputable section

private theorem m22 : M 22=60 := by decide
private theorem m23 : M 23=60 := by decide
private theorem m0 : M 0=60 := by decide
private theorem m24 : M 24=61 := by decide

def j22 (j : Fin 60) : Fin R := roster ⟨22,Fin.cast m22.symm j⟩
def j23 (j : Fin 60) : Fin R := roster ⟨23,Fin.cast m23.symm j⟩
def j0 (j : Fin 60) : Fin R := roster ⟨0,Fin.cast m0.symm j⟩
def j24 (j : Fin 61) : Fin R := roster ⟨24,Fin.cast m24.symm j⟩
def near : Fin 60 := 49

def ownerAxis : ListOf R 25 := fun l => Pi.single (roster.symm l).1 1
def fullAxis : ListOf R 25 := fun l => Pi.single (nxt (roster.symm l).1 1) 1

def midLocal (Y : Matrix (Fin 60) (Fin 100) ℂ) (p : Σ g : Owners, Fin (M g)) : Coords 100 :=
  if h : p.1=22 then Y (Fin.cast ((congrArg M h).trans m22) p.2)
  else if h : p.1=23 then successorRows (Fin.cast ((congrArg M h).trans m23) p.2)
  else if h : p.1=0 then coordHead 60 40 (Fin.cast ((congrArg M h).trans m0) p.2)
  else if h : p.1=24 then takeBy (tailIdx 39 61) (Fin.cast ((congrArg M h).trans m24) p.2) else 0

def middleMarks (Y : Matrix (Fin 60) (Fin 100) ℂ) : ListOf R 100 := midLocal Y ∘ roster.symm

theorem donor_eq (Y : Matrix (Fin 60) (Fin 100) ℂ) : labels (middleMarks Y) j22=Y := by
  ext i j
  change midLocal Y (roster.symm (roster ⟨22,Fin.cast m22.symm i⟩)) j=Y i j
  rw [roster.symm_apply_apply]
  simp [midLocal]

theorem successor_eq (Y : Matrix (Fin 60) (Fin 100) ℂ) :
    labels (middleMarks Y) j23=successorRows := by
  ext i j
  change midLocal Y (roster.symm (roster ⟨23,Fin.cast m23.symm i⟩)) j=successorRows i j
  rw [roster.symm_apply_apply]
  simp [midLocal]

theorem receiver_eq (Y : Matrix (Fin 60) (Fin 100) ℂ) :
    labels (middleMarks Y) j0=coordHead 60 40 := by
  ext i j
  change midLocal Y (roster.symm (roster ⟨0,Fin.cast m0.symm i⟩)) j=coordHead 60 40 i j
  rw [roster.symm_apply_apply]
  simp [midLocal]

def zLocal (p : Σ g : Owners, Fin (M g)) : Coords 185 :=
  if h : p.1=0 then coordHead 121 64 (Fin.castAdd 61 (Fin.cast ((congrArg M h).trans m0) p.2))
  else if h : p.1=24 then coordHead 121 64 (Fin.natAdd 60 (Fin.cast ((congrArg M h).trans m24) p.2))
  else if p = ⟨22,Fin.cast m22.symm near⟩ then Pi.single (121 : Fin 185) 1 else 0

def thirdMarks : ListOf R 185 := zLocal ∘ roster.symm

def receiverThird (q : Fin 121) : Fin R := Sum.elim j0 j24 (finSumFinEquiv.symm q)

theorem third_head_eq : labels thirdMarks receiverThird=coordHead 121 64 := by
  ext i j
  have he := finSumFinEquiv (m:=60) (n:=61) |>.apply_symm_apply i
  cases hh : (finSumFinEquiv (m:=60) (n:=61)).symm i with
  | inl a =>
      have ha : Fin.castAdd 61 a=i := by
        rwa [hh,finSumFinEquiv_apply_left] at he
      change zLocal (roster.symm (Sum.elim j0 j24 (finSumFinEquiv.symm i))) j=_
      rw [hh]
      change zLocal (roster.symm (roster ⟨0,Fin.cast m0.symm a⟩)) j=_
      rw [roster.symm_apply_apply]
      simp [zLocal,ha]
  | inr a =>
      have ha : Fin.natAdd 60 a=i := by
        rwa [hh,finSumFinEquiv_apply_right] at he
      change zLocal (roster.symm (Sum.elim j0 j24 (finSumFinEquiv.symm i))) j=_
      rw [hh]
      change zLocal (roster.symm (roster ⟨24,Fin.cast m24.symm a⟩)) j=_
      rw [roster.symm_apply_apply]
      simp [zLocal,ha]

theorem near_third_raw : thirdMarks (j22 near)=Pi.single (121 : Fin 185) 1 := by
  change zLocal (roster.symm (roster ⟨22,Fin.cast m22.symm near⟩))=_
  rw [roster.symm_apply_apply]
  simp [zLocal]

theorem near_third_projected :
    vecMul (thirdMarks (j22 near)) (coordProj 121 64)=Pi.single (0 : Fin 64) 1 := by
  rw [near_third_raw]
  change vecMul (Pi.single (121 : Fin 185) 1) ((takeBy (tailIdx 121 64))ᵀ)=_
  rw [Matrix.vecMul_transpose]
  funext j
  change ((takeBy (tailIdx 121 64)).mulVec (Pi.single (121 : Fin 185) 1)) j=_
  rw [takeBy_mulVec]
  have he : tailIdx 121 64 j=(121:Fin 185) ↔ j=0 := by
    have h0 : tailIdx 121 64 0=(121:Fin 185) := rfl
    rw [←h0,(tailIdx 121 64).injective.eq_iff]
  simp [Pi.single_apply,he]

theorem original_near_label : schedule (j22 near)=.near := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun w => localKind w.1 w.2
  change L (roster.symm (roster ⟨22,Fin.cast m22.symm near⟩))=_
  rw [roster.symm_apply_apply]
  have hp : p 22=48 := by decide
  have hu : parity 22=1 := by decide
  simp [L,localKind,hp,hu,near]

def firstCore : Fin 20 ↪ Fin 60 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩

theorem first_core_kept (j : Fin 20) : nearKeep (schedule (j22 (firstCore j)))=true := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun w => localKind w.1 w.2
  change nearKeep (L (roster.symm (roster ⟨22,Fin.cast m22.symm (firstCore j)⟩)))=true
  rw [roster.symm_apply_apply]
  have h : j.val < p 22 := lt_of_lt_of_le j.isLt (by decide)
  simp [L,localKind,firstCore,h,nearKeep]

theorem local22_near_legal (l : Fin 60) (hn : l≠near) :
    nearKindLegal (localKind 22 (Fin.cast m22.symm l)) := by
  have hp : p 22=48 := by decide
  have hu : parity 22=1 := by decide
  have hn' : l.val≠49 := fun h => hn (Fin.ext h)
  unfold localKind
  simp only [Fin.val_cast,hp,hu]
  split_ifs
  all_goals simp [nearKindLegal,hn'] at *
  all_goals norm_cast

theorem mulVec_on_one_third {n k e : ℕ} (A : Matrix (Fin n) (Fin k) ℂ)
    (hA : Function.Surjective A.mulVec) (l : Fin e) :
    Function.Surjective (Matrix.of fun i (v : Fin k × Fin e) => A i v.1 * (Pi.single l 1 : Coords e) v.2).mulVec := by
  classical
  intro b
  obtain ⟨x,hx⟩ := hA b
  refine ⟨fun p => x p.1,funext fun i => ?_⟩
  rw [←hx]
  simp [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type,Pi.single_apply,ite_mul]

/-- Actual receiver 0 at the (25,100,185;1502) paper roster obtains all
21 rows of its secondary donor's near-satellite slot. One physical middle
tuple realizes the successor kernel, original receiver quotient, and
rank of the same literal projected rows. -/
theorem g0_near_21_physical :
    ∃ (Y : Matrix (Fin 60) (Fin 100) ℂ) (F : Matrix (Fin 100) (Fin 40) ℂ)
      (W : Matrix (Fin 20) (Fin 60) ℂ),
    QuotientSplit (labels (middleMarks Y) j23) F ∧
    QuotientSplit (labels (middleMarks Y) j0) (coordProj 60 40) ∧
    QuotientSplit (labels thirdMarks receiverThird) (coordProj 121 64) ∧
    W*(labels (middleMarks Y) j22*F)=0 ∧
    (∀ t : Fin 21,
      box (Pi.single 0 1)
        ((nearFrame (fun l => nearKeep (schedule (j22 l))) near W*Y) t)
        (thirdMarks (j22 near)) ∈
      splitActual ownerAxis (middleMarks Y) thirdMarks fullAxis
        center (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor)) ∧
    Function.Surjective
      (Matrix.of fun (t : Fin 21) (pr : Fin 40 × Fin 64) =>
        vecMul ((nearFrame (fun l => nearKeep (schedule (j22 l))) near W * Y) t)
          (coordProj 60 40) pr.1 *
        vecMul (thirdMarks (j22 near)) (coordProj 121 64) pr.2).mulVec := by
  have hN : nearKeep (schedule (j22 near))=false := by rw [original_near_label]; rfl
  obtain ⟨F,Y,W,hF,_,hw,hSurj⟩ :=
    realize_near_middle (d:=20) successorRows (coordProj 60 40)
      successorRows_surj successorRows_project (by decide) (by decide) (by decide) (by decide)
      (fun l => nearKeep (schedule (j22 l))) near firstCore first_core_kept hN
  refine ⟨Y,F,W,?_,?_,?_,?_,?_,?_⟩
  · rw [successor_eq]
    exact hF
  · rw [receiver_eq]
    exact representative_middle_quotient
  · rw [third_head_eq]
    exact ⟨coordHead_kill 121 64,⟨takeBy (tailIdx 121 64),coordProj_lift 121 64⟩,
      ⟨(coordHead 121 64)ᵀ,takeBy (tailIdx 121 64),coord_split_matrix 121 64⟩⟩
  · rwa [donor_eq]
  · have qi : QuotientSplit (labels (middleMarks Y) j23) F := by simpa only [successor_eq] using hF
    have hw' : W*(labels (middleMarks Y) j22*F)=0 := by rwa [donor_eq]
    have hown (l : Fin 60) : ownerAxis (j22 l)=Pi.single 22 1 := by
      change Pi.single (roster.symm (roster ⟨22,Fin.cast m22.symm l⟩)).1 1=_
      rw [roster.symm_apply_apply]
    have hsucc (l : Fin 60) : ownerAxis (j23 l)=Pi.single 23 1 := by
      change Pi.single (roster.symm (roster ⟨23,Fin.cast m23.symm l⟩)).1 1=_
      rw [roster.symm_apply_apply]
    have hfull (l : Fin 60) : fullAxis (j22 l)=Pi.single 23 1 := by
      change Pi.single (nxt (roster.symm (roster ⟨22,Fin.cast m22.symm l⟩)).1 1) 1=_
      rw [roster.symm_apply_apply]
      rfl
    have hC (l : Fin 60) : center (j22 l)=23 := by
      change (((roster.symm (roster ⟨22,Fin.cast m22.symm l⟩)).1.val+1 : ℕ):ℂ) = 23
      rw [roster.symm_apply_apply]
      change ((23:ℕ):ℂ)=23
      norm_num
    have hA (l : Fin 60) : primaryColor (j22 l)=Pi.single 24 1 := by
      change Pi.single (nxt (roster.symm (roster ⟨22,Fin.cast m22.symm l⟩)).1 2) 1=_
      rw [roster.symm_apply_apply]
      rfl
    have hB (l : Fin 60) : secondaryColor (j22 l)=Pi.single 0 1 := by
      change Pi.single (nxt (roster.symm (roster ⟨22,Fin.cast m22.symm l⟩)).1 3) 1=_
      rw [roster.symm_apply_apply]
      have h₀ : nxt (22:Owners) 3=0 := by decide
      change (Pi.single (nxt (22:Owners) 3) 1 : Coords 25) = Pi.single 0 1
      rw [h₀]
    have hLegal (l : Fin 60) (hn : j22 l≠j22 near) : nearKindLegal (schedule (j22 l)) := by
      let L : (Σ g : Owners, Fin (M g)) → Prop :=
        fun w => nearKindLegal (localKind w.1 w.2)
      change L (roster.symm (roster ⟨22,Fin.cast m22.symm l⟩))
      rw [roster.symm_apply_apply]
      exact local22_near_legal l (fun eq => hn (congrArg j22 eq))
    intro t
    have hh := actual_near_rows schedule primaryColor secondaryColor 0 ownerAxis
      (middleMarks Y) thirdMarks fullAxis center j22 j23 near
      (fun l => (hown l).trans (hown near).symm)
      (fun l => (hfull l).trans (hfull near).symm)
      (fun l => (hC l).trans (hC near).symm)
      (fun l => (hsucc l).trans (hfull near).symm)
      F qi W hw' original_near_label
      (fun l => (hA l).trans (hA near).symm)
      (fun l => (hB l).trans (hB near).symm) hLegal t
    rwa [hB near,donor_eq] at hh
  · have hh (t : Fin 21) (k : Fin 40) :
        vecMul ((nearFrame (fun l => nearKeep (schedule (j22 l))) near W * Y) t)
          (coordProj 60 40) k =
        (nearFrame (fun l => nearKeep (schedule (j22 l))) near W *
          (Y*coordProj 60 40)) t k := by
      rw [←Matrix.mul_apply_eq_vecMul,Matrix.mul_assoc]
    simp_rw [hh,near_third_projected]
    exact mulVec_on_one_third _ hSurj (0 : Fin 64)

#print axioms g0_near_21_physical
end
end BraidRepNearActualAudit
