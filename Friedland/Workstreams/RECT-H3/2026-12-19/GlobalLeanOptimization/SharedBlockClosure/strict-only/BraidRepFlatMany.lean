import BraidRepNearActual

open scoped Topology BigOperators
open Matrix Filter RectangularH3.Packet RectangularH3.SmallWide.Split153
open BraidNearFrameAudit BraidNearAudit BraidConcreteAudit BraidFarAudit BraidValidityAudit
namespace BraidFlatManyAudit
noncomputable section

/-- Every satellite of a single unoverlaid donor uses the same weights and marks.
The original coefficient mask is fixed; only the ordinary evaluation changes. -/
theorem realize_fixed_mask_many {ι : Type*} [Fintype ι] {m b s k d : ℕ}
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hu : Function.Surjective U.mulVec) (hq : farRank (U*Q)) (hs : k≤s)
    (hm : m≤b) (hDim : m=(b-s)+d) (hCap : d+1≤k)
    (keep : Fin m → Bool) (eval : ι → Fin m) (core : Fin d ↪ Fin m)
    (hkeep : ∀ j, keep (core j)=true) (heval : ∀ i, keep (eval i)=false) :
    ∃ (F : Matrix (Fin b) (Fin (b-s)) ℂ) (Y : Matrix (Fin m) (Fin b) ℂ)
      (W : Matrix (Fin d) (Fin m) ℂ),
      QuotientSplit U F ∧ Spark (Y*F) ∧ W*(Y*F)=0 ∧
      ∀ i, Function.Surjective ((nearFrame keep (eval i) W)*(Y*Q)).mulVec := by
  classical
  let weights (Z : Matrix (Fin m) (Fin (b-s)) ℂ) : Matrix (Fin d) (Fin m) ℂ :=
    if h : Spark Z then Classical.choose (kernel_frame_on_core Z h hDim core) else 0
  have weights_ok (Z : Matrix (Fin m) (Fin (b-s)) ℂ) (h : Spark Z) :
      weights Z*Z=0 ∧ ∀ i j, weights Z i (core j) = if i=j then 1 else 0 := by
    simpa only [weights,dif_pos h] using Classical.choose_spec (kernel_frame_on_core Z h hDim core)
  let X : ι → Matrix (Fin 0) (Fin k) ℂ := fun _ => 0
  let A := fun Z i => nearFrame keep (eval i) (weights Z)
  have hX : ∀ i, Function.Surjective (X i).mulVec :=
    fun _ _ => ⟨0,funext fun x => Fin.elim0 x⟩
  have hA : ∀ Z, Spark Z → ∀ i, Function.Surjective (A Z i).mulVec := by
    intro Z h i
    exact near_frame_surj keep (eval i) core hkeep (heval i) _ (weights_ok Z h).2
  obtain ⟨F,Y,hF,hSpark,_,_,hSlot⟩ :=
    active_step X A hX hA (fun _ => by simpa using hCap) hm U Q hu hq hs
  refine ⟨F,Y,weights (Y*F),hF,hSpark,(weights_ok _ hSpark).1,?_⟩
  intro i v
  obtain ⟨x,hx⟩ := hSlot i (Sum.elim Fin.elim0 v)
  refine ⟨x,funext fun j => ?_⟩
  have hz := congrFun hx (Sum.inr j)
  rw [stackRows_mulVec] at hz
  exact hz

/-- A flat far, unlike a grouped far, has no internal source weight to suppress.
Multiplication by its nonzero centre removes the scalar gamma inverse from
the actual derivative, without altering the original configuration. -/
theorem actual_flat_rows {a b c r m s d : ℕ}
    (P : Fin r → Kind a) (A B : ListOf r a) (k₀ : Fin a)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ) (j : Fin m → Fin r) (u : Fin s → Fin r) (v : Fin m)
    (ho : ∀ l, x (j l)=x (j v)) (hf : ∀ l, f (j l)=f (j v))
    (hc : ∀ l, center (j l)=center (j v)) (hu : ∀ l, x (u l)=f (j v))
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (q : QuotientSplit (labels y u) F)
    (W : Matrix (Fin d) (Fin m) ℂ) (hw : W*(labels y j*F)=0)
    (γ : ℂ) (hg : γ≠0) (he : P (j v)=.flatFar γ)
    (hA : ∀ l, A (j l)=A (j v)) (hB : ∀ l, B (j l)=B (j v))
    (hl : ∀ l, j l≠j v → foreignFar γ (P (j l))) :
    ∀ t : Fin (d+1),
      box (B (j v)) ((nearFrame (fun l => nearKeep (P (j l))) v W * labels y j) t) (z (j v)) ∈
        splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) := by
  classical
  intro t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · let s₀ : Fin r → ℂ := fun _ => 0
    let p₀ : Plan Unit x f s₀ := ⟨fun _ => j v,fun _ => j v,fun _ => rfl,fun _ => rfl,fun _ => Or.inl rfl⟩
    have hFront : front x y z f s₀ p₀ ≤
        splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) :=
      front_splitActual x y z f center _ _ s₀ p₀
        (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ _ => Or.inl rfl)
    have hOrd : (nearFrame (fun l => nearKeep (P (j l))) v W * labels y j) (Fin.last d) = y (j v) := by
      funext u₀
      simp [nearFrame,labels,Matrix.mul_apply,ite_mul]
    rw [hOrd]
    have hBase : tangentRows x y z ≤ front x y z f s₀ p₀ := le_sup_left
    exact hFront (hBase (first_mem x y z (j v) (B (j v))))
  · have hw' : vecMul (W i) (labels y j*F)=0 := by
      funext l
      have hh := congrFun (congrFun hw i) l
      simpa only [Matrix.mul_apply_eq_vecMul,Matrix.zero_apply,Pi.zero_apply] using hh
    have hrow := scheduled_far_residual P A B k₀ x y z f center (j v) j u ho hf hc hu F q
      (W i) hw' γ (fun _ => 0) (fun _ _ => 0) hg
      (fun ρ k => by rw [he]; rfl) hA hB
      (Eventually.of_forall fun ρ l h => Or.inl (foreign_atCoord (hl l h) ρ k₀))
      (Eventually.of_forall fun ρ l k =>
        if h : j l=j v then Or.inr (Or.inr h) else Or.inl (foreign_atCoord (hl l h) ρ k))
    have hmul := Submodule.smul_mem _ γ hrow
    have hrewrite :
        γ • (∑ l, box (fun k => W i l * farKindValue γ (B (j v) k) (P (j l))) (y (j l)) (z (j v))) =
        box (B (j v)) ((nearFrame (fun l => nearKeep (P (j l))) v W * labels y j)
          i.castSucc) (z (j v)) := by
      funext z₀
      rw [Pi.smul_apply,Finset.sum_apply]
      simp only [smul_eq_mul,box,nearFrame,Matrix.mul_apply,Matrix.of_apply,
        Fin.lastCases_castSucc,labels,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hr (K : Kind a) (x₀ β y₀ z₁ : ℂ) :
          γ * (x₀ * farKindValue γ β K * (y₀ * z₁)) =
            β * ((if nearKeep K then x₀ else 0) * y₀ * z₁) := by
        cases K <;> simp [farKindValue,nearKeep] <;> field_simp [hg]
      exact hr (P (j l)) (W i l) _ _ _
    rwa [hrewrite] at hmul

#print axioms realize_fixed_mask_many
#print axioms actual_flat_rows
end
end BraidFlatManyAudit

namespace BraidRepFlatManyAudit
open BraidRep25Audit BraidRepLegalAudit BraidRepNearActualAudit
open BraidCoordinateQuotientAudit BraidNearRealizeAudit BraidFlatManyAudit
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

def evalFive : Fin 5 ↪ Fin 60 := ⟨fun i => ⟨if i.val=0 then 49 else 55+i.val,by
  have hh := i.isLt
  split_ifs <;> omega⟩,by
  intro i j h
  have hh := congrArg Fin.val h
  change (if i.val=0 then 49 else 55+i.val)=(if j.val=0 then 49 else 55+j.val) at hh
  apply Fin.ext
  split_ifs at hh <;> omega⟩

theorem eval_zero : evalFive 0=near := rfl

theorem eval_far (i : Fin 4) : schedule (j22 (evalFive i.succ)) =
    .flatFar (((i.val+2 : ℕ) : ℂ)) := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun w => localKind w.1 w.2
  change L (roster.symm (roster ⟨22,Fin.cast (by decide : M 22=60).symm (evalFive i.succ)⟩))=_
  rw [roster.symm_apply_apply]
  have hp : p 22=48 := by decide
  have hu : parity 22=1 := by decide
  have hv : (evalFive i.succ).val=56+i.val := by
    change (if i.val+1=0 then 49 else 55+(i.val+1))=56+i.val
    simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false]
    omega
  have h₁ : ¬56+i.val<48 := by omega
  have h₂ : ¬56+i.val<48+1 := by omega
  have h₃ : 56+i.val≠48+1 := by omega
  have hh : 56+i.val-(48+1+1)=6+i.val := by omega
  have h₄ : ¬6+i.val<6 := by omega
  have h₅ : 6+i.val-6+2=i.val+2 := by omega
  simp only [L,localKind,Fin.val_cast,hp,hu,hv,if_neg h₁,if_neg h₂,if_neg h₃,hh,
    if_neg h₄,h₅]

theorem keep_false (i : Fin 5) : nearKeep (schedule (j22 (evalFive i)))=false := by
  refine Fin.cases ?_ (fun u => ?_) i
  · rw [eval_zero,original_near_label]
    rfl
  · rw [eval_far]
    rfl

def slots : Fin 5 ↪ Fin 64 := ⟨fun i => ⟨if i.val=0 then 0 else 6+i.val,by
  have hh := i.isLt
  split_ifs <;> omega⟩,by
  intro i j h
  have hh := congrArg Fin.val h
  change (if i.val=0 then 0 else 6+i.val)=(if j.val=0 then 0 else 6+j.val) at hh
  apply Fin.ext
  split_ifs at hh <;> omega⟩

theorem j22_inj : Function.Injective j22 := by
  intro i j h
  have hh := roster.injective h
  exact Fin.ext (by simpa only [Fin.val_cast] using congrArg (fun p : Σ g : Owners, Fin (M g) => p.2.val) hh)

def scheduleFive : Fin 5 ↪ Fin R := ⟨j22 ∘ evalFive,j22_inj.comp evalFive.injective⟩

def thirdFive : ListOf R 185 :=
  Function.extend scheduleFive (fun i => Pi.single (tailIdx 121 64 (slots i)) 1) thirdMarks

theorem third_five_head : labels thirdFive receiverThird=coordHead 121 64 := by
  rw [←third_head_eq]
  ext i j
  change thirdFive (receiverThird i) j=thirdMarks (receiverThird i) j
  suffices hh : ¬∃ w, scheduleFive w=receiverThird i by
    rw [thirdFive,Function.extend_apply' _ _ _ hh]
  rintro ⟨w,hw⟩
  unfold receiverThird at hw
  cases hx : (finSumFinEquiv (m:=60) (n:=61)).symm i with
  | inl u =>
    simp only [hx,Sum.elim_inl] at hw
    have hw' := roster.injective hw
    exact (by decide : (22 : Owners)≠0) (congrArg Sigma.fst hw')
  | inr u =>
    simp only [hx,Sum.elim_inr] at hw
    have hw' := roster.injective hw
    exact (by decide : (22 : Owners)≠24) (congrArg Sigma.fst hw')

theorem third_five_project (i : Fin 5) :
    vecMul (thirdFive (j22 (evalFive i))) (coordProj 121 64) = Pi.single (slots i) 1 := by
  change vecMul (thirdFive (scheduleFive i)) (coordProj 121 64)=_
  have he : thirdFive (scheduleFive i)=Pi.single (tailIdx 121 64 (slots i)) 1 :=
    scheduleFive.injective.extend_apply _ _ _
  rw [he,show coordProj 121 64=(takeBy (tailIdx 121 64))ᵀ from rfl,Matrix.vecMul_transpose]
  funext j
  rw [takeBy_mulVec]
  simp [Pi.single_apply,(tailIdx 121 64).injective.eq_iff]

theorem mulVec_separate_slots {ι : Type*} [Fintype ι] {n k e : ℕ}
    (A : ι → Matrix (Fin n) (Fin k) ℂ) (hA : ∀ i, Function.Surjective (A i).mulVec)
    (g : ι ↪ Fin e) :
    Function.Surjective (Matrix.of fun (i : ι × Fin n) (p : Fin k × Fin e) =>
      A i.1 i.2 p.1 * (Pi.single (g i.1) 1 : Coords e) p.2).mulVec := by
  classical
  intro b
  choose x hx using fun i => hA i (fun j => b (i,j))
  let y : Fin k × Fin e → ℂ := fun p =>
    Function.extend g (fun i => x i p.1) (fun _ => 0) p.2
  refine ⟨y,funext fun i => ?_⟩
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type]
  have hf (j : Fin k) : y (j,g i.1)=x i.1 j := g.injective.extend_apply _ _ _
  simp only [Matrix.of_apply,Pi.single_apply,mul_ite,ite_mul,mul_one,mul_zero,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,hf]
  exact congrFun (hx i.1) i.2

theorem legal22 (v l : Fin 60) (hn : j22 l≠j22 v) :
    LegalPair (schedule (j22 v)) (schedule (j22 l)) := by
  unfold j22
  apply schedule_legal
  intro hh
  apply hn
  unfold j22
  exact congrArg (fun z : Fin (M 22) => roster ⟨22,z⟩) hh

/-- Receiver 0, donor 22: one actual triple of raw axes realizes the
original near plus each of its four flat-far slots; all 105 boxes
have jointly surjective projected rows. -/
theorem g0_near_flat_105_physical :
    ∃ (Y : Matrix (Fin 60) (Fin 100) ℂ) (F : Matrix (Fin 100) (Fin 40) ℂ)
      (W : Matrix (Fin 20) (Fin 60) ℂ),
    QuotientSplit (labels (middleMarks Y) j23) F ∧
    QuotientSplit (labels (middleMarks Y) j0) (coordProj 60 40) ∧
    QuotientSplit (labels thirdFive receiverThird) (coordProj 121 64) ∧
    W*(labels (middleMarks Y) j22*F)=0 ∧
    (∀ i : Fin 5, ∀ t : Fin 21,
      box (Pi.single 0 1)
        ((nearFrame (fun l => nearKeep (schedule (j22 l))) (evalFive i) W*Y) t)
        (thirdFive (j22 (evalFive i))) ∈
      splitActual ownerAxis (middleMarks Y) thirdFive fullAxis
        center (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor)) ∧
    Function.Surjective
      (Matrix.of fun (t : Fin 5 × Fin 21) (pr : Fin 40 × Fin 64) =>
        vecMul ((nearFrame (fun l => nearKeep (schedule (j22 l))) (evalFive t.1) W * Y) t.2)
          (coordProj 60 40) pr.1 *
        vecMul (thirdFive (j22 (evalFive t.1))) (coordProj 121 64) pr.2).mulVec := by
  obtain ⟨F,Y,W,hF,_,hw,hSurj⟩ :=
    realize_fixed_mask_many (d:=20) successorRows (coordProj 60 40)
      successorRows_surj successorRows_project (by decide) (by decide) (by decide) (by decide)
      (fun l => nearKeep (schedule (j22 l))) evalFive firstCore first_core_kept keep_false
  refine ⟨Y,F,W,?_,?_,?_,?_,?_,?_⟩
  · rw [successor_eq]
    exact hF
  · rw [receiver_eq]
    exact representative_middle_quotient
  · rw [third_five_head]
    exact ⟨coordHead_kill 121 64,⟨takeBy (tailIdx 121 64),coordProj_lift 121 64⟩,
      ⟨(coordHead 121 64)ᵀ,takeBy (tailIdx 121 64),coord_split_matrix 121 64⟩⟩
  · rwa [donor_eq]
  · have qi : QuotientSplit (labels (middleMarks Y) j23) F := by simpa only [successor_eq] using hF
    have hw' : W*(labels (middleMarks Y) j22*F)=0 := by rwa [donor_eq]
    have hown (l : Fin 60) : ownerAxis (j22 l)=Pi.single 22 1 := by simp [ownerAxis,j22]
    have hsucc (l : Fin 60) : ownerAxis (j23 l)=Pi.single 23 1 := by simp [ownerAxis,j23]
    have hfull (l : Fin 60) : fullAxis (j22 l)=Pi.single 23 1 := by
      simp only [fullAxis,j22,roster.symm_apply_apply]
      rfl
    have hC (l : Fin 60) : center (j22 l)=23 := by
      simp only [center,j22,roster.symm_apply_apply]
      change ((23:ℕ):ℂ)=23
      norm_num
    have hA (l : Fin 60) : primaryColor (j22 l)=Pi.single 24 1 := by
      simp only [primaryColor,j22,roster.symm_apply_apply]
      rfl
    have hB (l : Fin 60) : secondaryColor (j22 l)=Pi.single 0 1 := by
      simp only [secondaryColor,j22,roster.symm_apply_apply]
      have hz : nxt (22:Owners) 3=0 := by decide
      rw [hz]
    intro i t
    refine Fin.cases ?_ (fun v => ?_) i
    · rw [eval_zero]
      have hLegal (l : Fin 60) (hn : j22 l≠j22 near) : nearKindLegal (schedule (j22 l)) := by
        let L : (Σ g : Owners, Fin (M g)) → Prop :=
          fun w => nearKindLegal (localKind w.1 w.2)
        change L (roster.symm (roster ⟨22,Fin.cast (by decide : M 22=60).symm l⟩))
        rw [roster.symm_apply_apply]
        exact local22_near_legal l (fun eq => hn (congrArg j22 eq))
      have hh := actual_near_rows schedule primaryColor secondaryColor 0 ownerAxis
        (middleMarks Y) thirdFive fullAxis center j22 j23 near
        (fun l => (hown l).trans (hown near).symm)
        (fun l => (hfull l).trans (hfull near).symm)
        (fun l => (hC l).trans (hC near).symm)
        (fun l => (hsucc l).trans (hfull near).symm)
        F qi W hw' original_near_label
        (fun l => (hA l).trans (hA near).symm)
        (fun l => (hB l).trans (hB near).symm) hLegal t
      rwa [hB near,donor_eq] at hh
    · let s := evalFive v.succ
      have he : schedule (j22 s) = .flatFar (((v.val+2 : ℕ):ℂ)) := eval_far v
      have hg : ((v.val+2 : ℕ):ℂ)≠0 := by exact_mod_cast (by omega : v.val+2≠0)
      have hLegal (l : Fin 60) (hn : j22 l≠j22 s) :
          foreignFar (((v.val+2 : ℕ):ℂ)) (schedule (j22 l)) := by
        have hh := legal22 s l hn
        rw [he] at hh
        exact hh.2
      have hh := actual_flat_rows schedule primaryColor secondaryColor 0 ownerAxis
        (middleMarks Y) thirdFive fullAxis center j22 j23 s
        (fun l => (hown l).trans (hown s).symm)
        (fun l => (hfull l).trans (hfull s).symm)
        (fun l => (hC l).trans (hC s).symm)
        (fun l => (hsucc l).trans (hfull s).symm)
        F qi W hw' _ hg he
        (fun l => (hA l).trans (hA s).symm)
        (fun l => (hB l).trans (hB s).symm) hLegal t
      rwa [hB s,donor_eq] at hh
  · have hh (i : Fin 5) (t : Fin 21) (k : Fin 40) :
        vecMul ((nearFrame (fun l => nearKeep (schedule (j22 l))) (evalFive i) W * Y) t)
          (coordProj 60 40) k =
        (nearFrame (fun l => nearKeep (schedule (j22 l))) (evalFive i) W *
          (Y*coordProj 60 40)) t k := by
      rw [←Matrix.mul_apply_eq_vecMul,Matrix.mul_assoc]
    simp_rw [hh,third_five_project]
    exact mulVec_separate_slots _ hSurj slots

#print axioms g0_near_flat_105_physical
end
end BraidRepFlatManyAudit
