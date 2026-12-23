import PaperGammaConsistency1405

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap
noncomputable section
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I O : Type*} [Fintype I] [Fintype O]

/-- V24 (33) required direction.  The actual label relations give
a linear movement map from X to U.  We only need its kernel bound,
not an extra abstract equality or a different flag. -/
theorem paper_contact_D1_movement1405
    (K : I→Submodule ℂ W) (Γ : Matrix O I ℂ)
    (F : ∀ i,K i) (P : Submodule ℂ W) (FP : I→P)
    (hFP : ∀ i, (FP i).val=(F i).val)
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hspanP : LinearMap.range (Fintype.linearCombination ℂ FP)=⊤)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀ i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (g : ℕ) (hG : ∀ i, finrank ℂ ((K i)⊓P : Submodule ℂ W)=g) :
    ∃ mv : paperGammaX1405 K Γ P →ₗ[ℂ] paperContactMovement1405 P K FP,
      (∀ x i, (mv x).val (FP i)=P.mkQ (x.val i).val) ∧
      finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+
        Fintype.card O*finrank ℂ P ≤ finrank ℂ (LinearMap.range mv)+Fintype.card I*g := by
  classical
  let X := paperGammaX1405 K Γ P
  let S := Fintype.linearCombination ℂ FP
  obtain ⟨sec,hsection⟩ := S.exists_rightInverse_of_surjective hspanP
  have hS (v : I→ℂ) : (S v).val=paperSupport1405 K F v := by
    simp [S,paperSupport1405,Fintype.linearCombination_apply,hFP]
  let raw (x : X) : P →ₗ[ℂ] W ⧸ P :=
    (P.mkQ.comp (paperSupport1405 K x.val)).comp sec
  have hRead (x : X) (i : I) : raw x (FP i)=P.mkQ (x.val i).val := by
    let e : I→ℂ := Pi.single i 1
    have he : S e=FP i := by simp [S,e,Fintype.linearCombination_apply_single]
    have hsec : S (sec (FP i))=FP i := LinearMap.congr_fun hsection (FP i)
    have hzero : paperSupport1405 K F (sec (FP i)-e)=0 := by
      calc
        _ = (S (sec (FP i)-e)).val := (hS _).symm
        _ = 0 := by rw [map_sub,hsec,he,sub_self]; rfl
    have hp := paper_gamma_consistency1405 K Γ F P hspan hF hMax hSupportMax x.val x.property _ hzero
    have hp' : P.mkQ (paperSupport1405 K x.val (sec (FP i)-e))=0 := by
      apply LinearMap.mem_ker.mp
      exact (show paperSupport1405 K x.val (sec (FP i)-e)∈LinearMap.ker P.mkQ from by
        simpa only [Submodule.ker_mkQ] using hp)
    rw [map_sub,map_sub,sub_eq_zero] at hp'
    change P.mkQ (paperSupport1405 K x.val (sec (FP i))) = _
    rw [hp']
    congr 1
    simp [paperSupport1405,e,Fintype.linearCombination_apply_single]
  let read : X →ₗ[ℂ] (P →ₗ[ℂ] W ⧸ P) := {
    toFun := raw
    map_add' := by
      intro x y
      ext z
      change P.mkQ (∑ i, sec z i • ((x+y).val i).val) =
        P.mkQ (∑ i, sec z i • (x.val i).val)+P.mkQ (∑ i, sec z i • (y.val i).val)
      rw [←map_add]
      congr 1
      simp [smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      ext z
      change P.mkQ (∑ i, sec z i • ((c • x).val i).val) =
        c • P.mkQ (∑ i, sec z i • (x.val i).val)
      rw [←map_smul,Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change sec z i • c • (x.val i).val=c • sec z i • (x.val i).val
      rw [smul_smul,smul_smul,mul_comm] }
  let readU : X →ₗ[ℂ] ↥(paperContactMovement1405 P K FP) := read.codRestrict (paperContactMovement1405 P K FP) (fun x => by
    apply (paper_contact_mem1405 P K FP _).mpr
    intro i
    change raw x (FP i) ∈_
    rw [hRead]
    exact ⟨(x.val i).val,(x.val i).property,rfl⟩)
  let Z := LinearMap.ker readU
  have hZX (x : Z) (i : I) : (x.val.val i).val∈K i⊓P := by
    refine ⟨(x.val.val i).property,?_⟩
    have hz : readU x.val=0 := LinearMap.mem_ker.mp x.property
    have hz' : raw x.val (FP i)=0 := congrArg (fun U => U.val (FP i)) hz
    rw [hRead] at hz'
    rw [←Submodule.ker_mkQ P]
    exact LinearMap.mem_ker.mpr hz'
  let proj : Z →ₗ[ℂ] (∀ i, ↥(K i⊓P)) := by
    -- Construct the pointwise subtype-valued projection directly.
    exact LinearMap.pi (fun i =>
      ((((K i).subtype.comp (LinearMap.proj i : (∀i,K i) →ₗ[ℂ] K i)).comp X.subtype).comp Z.subtype).codRestrict
        (K i⊓P) (fun x=>hZX x i))
  have hinj : Function.Injective proj := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun v => (v i).val) h
  have hz := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hz
  simp only [hG,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  change finrank ℂ (LinearMap.ker readU)≤Fintype.card I*g at hz
  have hd := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥X)
    (V₂:=↥(paperContactMovement1405 P K FP)) readU
  have hspan' : Submodule.span ℂ (Set.range (fun i => (F i).val))=P :=
    (Fintype.range_linearCombination _ _).symm.trans hspan
  have hdim := paper_gamma_X_dimension1405 K Γ F P hspan' hF hMax
  change finrank ℂ X=_ at hdim
  exact ⟨readU,hRead,by omega⟩

theorem paper_contact_D1_lower1405
    (K : I→Submodule ℂ W) (Γ : Matrix O I ℂ)
    (F : ∀ i,K i) (P : Submodule ℂ W) (FP : I→P)
    (hFP : ∀ i, (FP i).val=(F i).val)
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hspanP : LinearMap.range (Fintype.linearCombination ℂ FP)=⊤)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀ i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (g : ℕ) (hG : ∀ i, finrank ℂ ((K i)⊓P : Submodule ℂ W)=g) :
    finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+
      Fintype.card O*finrank ℂ P ≤
      finrank ℂ (paperContactMovement1405 P K FP)+Fintype.card I*g := by
  obtain ⟨mv,_,hmv⟩ := paper_contact_D1_movement1405 K Γ F P FP hFP hspan hspanP
    hF hMax hSupportMax g hG
  exact hmv.trans (Nat.add_le_add_right (Submodule.finrank_le (LinearMap.range mv)) _)

#print axioms paper_contact_D1_movement1405
#print axioms paper_contact_D1_lower1405
end
end RectangularH3.PaperPencil
