import BraidRepSharedParity

open scoped Topology BigOperators
open Matrix Filter RectangularH3.Packet RectangularH3.SmallWide.Split153
open BraidNearFrameAudit BraidNearRealizeAudit BraidFlatManyAudit BraidParityAudit
open BraidConcreteAudit BraidValidityAudit
open BraidRep25Audit BraidRepLegalAudit BraidRepNearActualAudit BraidRepFlatManyAudit
open BraidCoordinateQuotientAudit BraidRepSharedParityAudit BraidParityReadbackAudit BraidRepParityActualAudit

namespace BraidRepPrimaryCoreAudit
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

def coreEval : Fin 44 ↪ Fin 60 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩

def coreAnchor (i : Fin 44) : Fin 21 ↪ Fin 60 :=
  ⟨fun j => ⟨j.val + if i.val≤j.val then 1 else 0,by have h := j.isLt; split_ifs <;> omega⟩,by
    intro j k h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change j.val + (if i.val≤j.val then 1 else 0) =
      k.val + (if i.val≤k.val then 1 else 0) at hh
    split_ifs at hh <;> omega⟩

def coreMask (i : Fin 44) (j : Fin 60) : Bool := priKeep j && decide (j≠coreEval i)

theorem core_eval_kind (i : Fin 44) :
    schedule (j23 (coreEval i))=.core (((i.val+1 : ℕ):ℂ)) := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun v => localKind v.1 v.2
  change L (roster.symm (roster ⟨23,Fin.cast (by decide : M 23=60).symm (coreEval i)⟩))=_
  rw [roster.symm_apply_apply]
  have hp : p 23=44 := by decide
  simp [L,localKind,coreEval,hp,i.isLt]

theorem core_anchor_kept (i : Fin 44) (j : Fin 21) :
    coreMask i (coreAnchor i j)=true := by
  have hh : (coreAnchor i j).val<44 := by
    change j.val + (if i.val≤j.val then 1 else 0)<44
    have h := j.isLt
    split_ifs <;> omega
  let u : Fin 44 := ⟨(coreAnchor i j).val,hh⟩
  have hu : coreEval u=coreAnchor i j := Fin.ext rfl
  have hne : coreAnchor i j≠coreEval i := by
    intro he
    have hv := congrArg Fin.val he
    change j.val + (if i.val≤j.val then 1 else 0)=i.val at hv
    split_ifs at hv <;> omega
  unfold coreMask priKeep
  rw [←hu,core_eval_kind,hu]
  simp [isCore,hne]

theorem core_eval_not_kept (i : Fin 44) : coreMask i (coreEval i)=false := by
  simp [coreMask]

def coreCount : Option (Fin 44) → ℕ
  | none => 21
  | some _ => 22

/-- Realize every primary core slot without CUBEROOT or a dense rank test.
The existing parity frame enters this same active step, not an independent specialization. -/
theorem realize_owner23_with_core :
    ∃ (F : Matrix (Fin 100) (Fin 39) ℂ) (U : RM)
      (Wp : Matrix (Fin 20) (Fin 60) ℂ) (C : Fin 44 → Matrix (Fin 21) (Fin 60) ℂ),
      QuotientSplit owner24Rows F ∧ Spark (U*F) ∧ Function.Surjective U.mulVec ∧
      farRank (U*coordProj 60 40) ∧ Wp*(U*F)=0 ∧ (∀ j, Wp j priNear=0) ∧
      (∀ i, C i*(U*F)=0) ∧
      Function.Surjective ((nearFrame priKeep priParity Wp)*(U*coordProj 60 40)).mulVec ∧
      ∀ i, Function.Surjective ((nearFrame (coreMask i) (coreEval i) (C i))*
        (U*coordProj 60 40)).mulVec := by
  classical
  let Wp (Z : Matrix (Fin 60) (Fin 39) ℂ) : Matrix (Fin 20) (Fin 60) ℂ :=
    if h : Spark Z then Classical.choose (masked_parity_bank Z h) else 0
  have hWp (Z : Matrix (Fin 60) (Fin 39) ℂ) (h : Spark Z) :
      Wp Z*Z=0 ∧ (∀ i, Wp Z i priNear=0) ∧
      ∀ i j, Wp Z i (priCore j)=if i=j then 1 else 0 := by
    simpa only [Wp,dif_pos h] using Classical.choose_spec (masked_parity_bank Z h)
  let C (Z : Matrix (Fin 60) (Fin 39) ℂ) (i : Fin 44) : Matrix (Fin 21) (Fin 60) ℂ :=
    if h : Spark Z then Classical.choose (kernel_frame_on_core Z h (by decide) (coreAnchor i)) else 0
  have hC (Z : Matrix (Fin 60) (Fin 39) ℂ) (h : Spark Z) (i : Fin 44) :
      C Z i*Z=0 ∧
      ∀ j k, C Z i j (coreAnchor i k)=if j=k then 1 else 0 := by
    simpa only [C,dif_pos h] using
      Classical.choose_spec (kernel_frame_on_core Z h (by decide) (coreAnchor i))
  let B : Option (Fin 44) → Matrix (Fin 0) (Fin 40) ℂ := fun _ => 0
  let A : Matrix (Fin 60) (Fin 39) ℂ → (i : Option (Fin 44)) →
      Matrix (Fin (coreCount i)) (Fin 60) ℂ := fun Z i => match i with
    | none => nearFrame priKeep priParity (Wp Z)
    | some j => nearFrame (coreMask j) (coreEval j) (C Z j)
  have hB : ∀ i, Function.Surjective (B i).mulVec :=
    fun _ _ => ⟨0,funext fun p => Fin.elim0 p⟩
  have hA : ∀ Z, Spark Z → ∀ i, Function.Surjective (A Z i).mulVec := by
    intro Z h i
    cases i with
    | none =>
      exact near_frame_surj priKeep priParity priCore pri_core_kept
        (by unfold priKeep; rw [pri_kind_parity]; rfl) _ (hWp Z h).2.2
    | some i =>
      exact near_frame_surj (coreMask i) (coreEval i) (coreAnchor i) (core_anchor_kept i)
        (core_eval_not_kept i) _ (hC Z h i).2
  have hCap : ∀ i, 0+coreCount i≤40 := by
    intro i
    cases i with
    | none => decide
    | some i =>
      change 0+22≤40
      decide
  obtain ⟨F,U,hF,hSpark,hU,hUQ,hSlot⟩ :=
    active_step B A hB hA hCap (by decide)
      owner24Rows (coordProj 60 40) owner24_surj owner24_project (by decide)
  have strip (i : Option (Fin 44)) : Function.Surjective (A (U*F) i*(U*coordProj 60 40)).mulVec := by
    intro v
    obtain ⟨x,hx⟩ := hSlot i (Sum.elim Fin.elim0 v)
    refine ⟨x,funext fun j => ?_⟩
    have hz := congrFun hx (Sum.inr j)
    rw [stackRows_mulVec] at hz
    exact hz
  exact ⟨F,U,Wp (U*F),C (U*F),hF,hSpark,hU,hUQ,(hWp _ hSpark).1,(hWp _ hSpark).2.1,
    (fun i => (hC _ hSpark i).1),strip none,fun i => strip (some i)⟩

theorem actual_core_frame {a b c r m s d : ℕ}
    (P : Fin r → Kind a) (A B : ListOf r a) (k₀ : Fin a)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ) (j : Fin m → Fin r) (u : Fin s → Fin r) (v : Fin m)
    (hj : Function.Injective j)
    (ho : ∀ l, x (j l)=x (j v)) (hf : ∀ l, f (j l)=f (j v))
    (hc : ∀ l, center (j l)=center (j v)) (hu : ∀ l, x (u l)=f (j v))
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (q : QuotientSplit (labels y u) F)
    (W : Matrix (Fin d) (Fin m) ℂ) (hw : W*(labels y j*F)=0)
    (s₀ : ℂ) (he : P (j v)=.core s₀)
    (hA : ∀ l, A (j l)=A (j v)) (hB : ∀ l, B (j l)=B (j v))
    (hl : ∀ l, j l≠j v → legalKind s₀ (P (j l))) :
    ∀ t : Fin (d+1),
      box (A (j v)) ((nearFrame (fun l => isCore (P (j l)) && decide (l≠v)) v W *
        labels y j) t) (z (j v)) ∈
        splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) := by
  classical
  intro t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · have hOrd :
        (nearFrame (fun l => isCore (P (j l)) && decide (l≠v)) v W * labels y j) (Fin.last d) =
          y (j v) := by
      funext u₀
      simp [nearFrame,labels,Matrix.mul_apply,ite_mul]
    rw [hOrd]
    exact ordinary_actual P A B k₀ x y z f center (j v) _
  · have hw' : vecMul (W i) (labels y j*F)=0 := by
      funext l
      have hh := congrFun (congrFun hw i) l
      simpa only [Matrix.mul_apply_eq_vecMul,Matrix.zero_apply,Pi.zero_apply] using hh
    have hrow := scheduled_original_core P A B k₀ x y z f center (j v) j u ho hf hc hu
      F q (W i) hw' s₀ he hA hB hl
    have hr : (nearFrame (fun l => isCore (P (j l)) && decide (l≠v)) v W * labels y j) i.castSucc =
        ∑ l, if j l≠j v ∧ isCore (P (j l))=true then W i l • y (j l) else 0 := by
      funext pr
      simp [nearFrame,labels,Matrix.mul_apply,ite_mul,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      simp only [hj.eq_iff,and_comm]
      split_ifs <;> simp [Pi.smul_apply,smul_eq_mul]
    rwa [hr]

#print axioms realize_owner23_with_core
#print axioms actual_core_frame
end
end BraidRepPrimaryCoreAudit

namespace BraidRepPrimaryCoreAudit
open BraidNearAudit
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

def coreLane : Fin 44 ↪ Fin 64 := ⟨fun i => ⟨14+i.val,by have h := i.isLt; omega⟩,
  fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem j23_inj : Function.Injective j23 := by
  intro i j h
  have hh := roster.injective h
  have h' := congrArg (fun p : Σ g : Owners, Fin (M g) => p.2.val) hh
  exact Fin.ext h'

def coreLabels : Fin 44 ↪ Fin R := ⟨j23 ∘ coreEval,j23_inj.comp coreEval.injective⟩

def coreThird : ListOf R 185 :=
  Function.extend coreLabels (fun i => Pi.single (tailIdx 121 64 (coreLane i)) 1) parityThird

theorem core_proj (i : Fin 44) :
    vecMul (coreThird (j23 (coreEval i))) (coordProj 121 64)=Pi.single (coreLane i) 1 := by
  change vecMul (coreThird (coreLabels i)) (coordProj 121 64)=_
  have h : coreThird (coreLabels i)=Pi.single (tailIdx 121 64 (coreLane i)) 1 :=
    coreLabels.injective.extend_apply _ _ _
  rw [h,show coordProj 121 64=(takeBy (tailIdx 121 64))ᵀ from rfl,Matrix.vecMul_transpose]
  funext j
  rw [takeBy_mulVec]
  simp [Pi.single_apply,(tailIdx 121 64).injective.eq_iff]

theorem owner_coreLabel (i : Fin 44) : owner (coreLabels i)=23 := own23 (coreEval i)

theorem core_third_head : labels coreThird receiverThird=coordHead 121 64 := by
  rw [←parityThird_head]
  ext i j
  change coreThird (receiverThird i) j=parityThird (receiverThird i) j
  have ho : owner (receiverThird i)=0 ∨ owner (receiverThird i)=24 := by
    unfold receiverThird
    cases (finSumFinEquiv (m:=60) (n:=61)).symm i with
    | inl u => exact Or.inl (own0 u)
    | inr u => exact Or.inr (own24 u)
  have h : ¬∃ s, coreLabels s=receiverThird i := by
    rintro ⟨s,hs⟩
    have hb := congrArg owner hs
    rw [owner_coreLabel] at hb
    rw [←hb] at ho
    exact ho.elim (by decide) (by decide)
  rw [coreThird,Function.extend_apply' _ _ _ h]

theorem core_third_old (t : ActiveTag) : coreThird (source t)=parityThird (source t) := by
  have h : ¬∃ s, coreLabels s=source t := by
    rintro ⟨s,hs⟩
    have hb := congrArg owner hs
    rw [owner_coreLabel] at hb
    rcases t with ⟨i,j⟩ | (j | j)
    · change 23=owner (j22 (evalFive i)) at hb
      rw [own22] at hb
      exact (by decide : (23 : Owners)≠22) hb
    · change j23 (coreEval s)=j23 priParity at hs
      have hs' := congrArg Fin.val (j23_inj hs)
      change s.val=44 at hs'
      have hv := s.isLt
      omega
    · change 23=owner (j22 secParity) at hb
      rw [own22] at hb
      exact (by decide : (23 : Owners)≠22) hb
  rw [coreThird,Function.extend_apply' _ _ _ h]

theorem core_legal23 (v l : Fin 60) (s₀ : ℂ) (he : schedule (j23 v)=.core s₀)
    (hn : j23 l≠j23 v) : legalKind s₀ (schedule (j23 l)) := by
  have hh := legal23 v l hn
  rw [he] at hh
  exact hh

def coreMiddle (U : RM) (C : Fin 44 → Matrix (Fin 21) (Fin 60) ℂ)
    (i : Fin 44) (t : Fin 22) : Coords 100 :=
  (nearFrame (coreMask i) (coreEval i) (C i)*U) t

theorem physical_core (U Y : RM) (F : Matrix (Fin 100) (Fin 39) ℂ)
    (C : Fin 44 → Matrix (Fin 21) (Fin 60) ℂ)
    (hF : QuotientSplit (labels (bothMiddle U Y) j24) F)
    (hw : ∀ i, C i*(labels (bothMiddle U Y) j23*F)=0) (i : Fin 44) (t : Fin 22) :
    box (Pi.single 0 1) (coreMiddle U C i t) (coreThird (j23 (coreEval i))) ∈
      splitActual ownerAxis (bothMiddle U Y) coreThird fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor) := by
  have hA : primaryColor (j23 (coreEval i))=Pi.single 0 1 := by
    rw [colorA_eq,own23,show nxt (23:Owners) 2=0 by decide]
  have hh := actual_core_frame schedule primaryColor secondaryColor 0 ownerAxis
    (bothMiddle U Y) coreThird fullAxis center j23 j24 (coreEval i) j23_inj
    (fun l => by rw [own_eq,own_eq,own23,own23])
    (fun l => by rw [full_eq,full_eq,own23,own23])
    (fun l => by rw [ctr_eq,ctr_eq,own23,own23])
    (fun l => by rw [own_eq,full_eq,own24,own23]; rfl)
    F hF (C i) (hw i) _ (core_eval_kind i)
    (fun l => by rw [colorA_eq,colorA_eq,own23,own23])
    (fun l => by rw [colorB_eq,colorB_eq,own23,own23])
    (fun l hn => core_legal23 _ _ _ (core_eval_kind i) hn) t
  rwa [hA,both23] at hh

def oldGrid (U Y : RM) (Wp Ws : Matrix (Fin 20) (Fin 60) ℂ) :
    Matrix ActiveTag (Fin 40 × Fin 64) ℂ :=
  Matrix.of fun t p => vecMul (middleRow U Y Wp Ws t) (coordProj 60 40) p.1 *
    vecMul (coreThird (source t)) (coordProj 121 64) p.2

def coreGrid (U : RM) (C : Fin 44 → Matrix (Fin 21) (Fin 60) ℂ) :
    Matrix (Fin 44 × Fin 22) (Fin 40 × Fin 64) ℂ :=
  Matrix.of fun t p => vecMul (coreMiddle U C t.1 t.2) (coordProj 60 40) p.1 *
    vecMul (coreThird (j23 (coreEval t.1))) (coordProj 121 64) p.2

theorem merge_disjoint_rows {α β γ : Type*} [Fintype γ] (L : Matrix α γ ℂ)
    (R : Matrix β γ ℂ) (P : γ → Prop) [DecidablePred P]
    (hL : ∀ i c, ¬P c → L i c=0) (hR : ∀ i c, P c → R i c=0)
    (leftSurj : Function.Surjective L.mulVec) (rightSurj : Function.Surjective R.mulVec) :
    Function.Surjective (Matrix.of fun (i : α ⊕ β) c =>
      Sum.elim (fun k => L k c) (fun k => R k c) i).mulVec := by
  intro w
  obtain ⟨x,hx⟩ := leftSurj (w ∘ Sum.inl)
  obtain ⟨y,hy⟩ := rightSurj (w ∘ Sum.inr)
  refine ⟨fun c => if P c then x c else y c,funext fun i => ?_⟩
  cases i with
  | inl i =>
    have h := congrFun hx i
    change _ = w (Sum.inl i) at h
    rw [←h,Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro c _
    change L i c*(if P c then x c else y c)=L i c*x c
    split_ifs with hp
    · rfl
    · simp [hL i c hp]
  | inr i =>
    have h := congrFun hy i
    change _ = w (Sum.inr i) at h
    rw [←h,Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro c _
    change R i c*(if P c then x c else y c)=R i c*y c
    split_ifs with hp
    · simp [hR i c hp]
    · rfl

theorem oldGrid_low (U Y : RM) (Wp Ws : Matrix (Fin 20) (Fin 60) ℂ)
    (i : ActiveTag) (c : Fin 40 × Fin 64) (hc : ¬c.2.val<14) :
    oldGrid U Y Wp Ws i c=0 := by
  simp only [oldGrid,Matrix.of_apply,core_third_old]
  rcases i with ⟨i,j⟩ | (j | j)
  · change _ * vecMul (parityThird (j22 (evalFive i))) (coordProj 121 64) c.2=0
    rw [parityThird_five,third_five_project]
    have hslot : (slots i).val<14 := by
      change (if i.val=0 then 0 else 6+i.val)<14
      have hi := i.isLt
      split_ifs <;> omega
    have he : c.2≠slots i := fun h => hc (by rw [h]; exact hslot)
    simp [he]
  · change _ * vecMul (parityThird (j23 priParity)) (coordProj 121 64) c.2=0
    rw [parityThird_special (Or.inl rfl)]
    have he : c.2≠11 := by intro h; apply hc; rw [h]; decide
    simp [he]
  · change _ * vecMul (parityThird (j22 secParity)) (coordProj 121 64) c.2=0
    rw [parityThird_special (Or.inr rfl)]
    have he : c.2≠11 := by intro h; apply hc; rw [h]; decide
    simp [he]

theorem coreGrid_high (U : RM) (C : Fin 44 → Matrix (Fin 21) (Fin 60) ℂ)
    (i : Fin 44 × Fin 22) (c : Fin 40 × Fin 64) (hc : c.2.val<14) :
    coreGrid U C i c=0 := by
  simp only [coreGrid,Matrix.of_apply,core_proj]
  have he : c.2≠coreLane i.1 := by
    intro h
    rw [h] at hc
    change 14+i.1.val<14 at hc
    omega
  simp [he]

theorem coreGrid_rank (U : RM) (C : Fin 44 → Matrix (Fin 21) (Fin 60) ℂ)
    (h : ∀ i, Function.Surjective ((nearFrame (coreMask i) (coreEval i) (C i))*
      (U*coordProj 60 40)).mulVec) :
    Function.Surjective (coreGrid U C).mulVec := by
  have he (i : Fin 44) (t : Fin 22) (k : Fin 40) :
      vecMul (coreMiddle U C i t) (coordProj 60 40) k =
        (nearFrame (coreMask i) (coreEval i) (C i)*(U*coordProj 60 40)) t k :=
    proj_nearFrame _ _ _ _ _ _
  simp_rw [coreGrid,core_proj,he]
  exact mulVec_separate_slots _ h coreLane

/-- Geometry-only adapters: the previously checked local near, flat and
parity readbacks already accept arbitrary third marks. No old rank test
or coefficient-bank construction is repeated. -/
theorem sat_actual_at_third (z : ListOf R 185) (U Y : RM) (F : Matrix (Fin 100) (Fin 40) ℂ)
    (Ws : Matrix (Fin 20) (Fin 60) ℂ)
    (hF : QuotientSplit (labels (bothMiddle U Y) j23) F)
    (hK : Ws*(labels (bothMiddle U Y) j22*F)=0)
    (i : Fin 5) (t : Fin 21) :
    box (Pi.single 0 1) (middleRow U Y 0 Ws (.inl (i,t))) (z (source (.inl (i,t)))) ∈
      splitActual ownerAxis (bothMiddle U Y) z fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor) := by
  have hown (l : Fin 60) : ownerAxis (j22 l)=Pi.single 22 1 := by rw [own_eq,own22]
  have hsucc (l : Fin 60) : ownerAxis (j23 l)=Pi.single 23 1 := by rw [own_eq,own23]
  have hfull (l : Fin 60) : fullAxis (j22 l)=Pi.single 23 1 := by rw [full_eq,own22]; rfl
  have hC (l : Fin 60) : center (j22 l)=23 := by rw [ctr_eq,own22]; rfl
  have hA (l : Fin 60) : primaryColor (j22 l)=Pi.single 24 1 := by rw [colorA_eq,own22]; rfl
  have hB (l : Fin 60) : secondaryColor (j22 l)=Pi.single 0 1 := by
    rw [colorB_eq,own22,show nxt (22:Owners) 3=0 by decide]
  change box (Pi.single 0 1) ((nearFrame secKeep (evalFive i) Ws*Y) t)
    (z (j22 (evalFive i))) ∈ _
  refine Fin.cases ?_ (fun v => ?_) i
  · rw [eval_zero]
    have hLegal (l : Fin 60) (hn : j22 l≠j22 near) : nearKindLegal (schedule (j22 l)) := by
      let L : (Σ g : Owners, Fin (M g)) → Prop := fun w => nearKindLegal (localKind w.1 w.2)
      change L (roster.symm (roster ⟨22,Fin.cast (by decide : M 22=60).symm l⟩))
      rw [roster.symm_apply_apply]
      exact local22_near_legal l (fun eq => hn (congrArg j22 eq))
    have hh := actual_near_rows schedule primaryColor secondaryColor 0 ownerAxis
      (bothMiddle U Y) z fullAxis center j22 j23 near
      (fun l => (hown l).trans (hown near).symm)
      (fun l => (hfull l).trans (hfull near).symm)
      (fun l => (hC l).trans (hC near).symm)
      (fun l => (hsucc l).trans (hfull near).symm)
      F hF Ws hK original_near_label
      (fun l => (hA l).trans (hA near).symm)
      (fun l => (hB l).trans (hB near).symm) hLegal t
    rwa [hB near,both22] at hh
  · let s := evalFive v.succ
    have he : schedule (j22 s) = .flatFar (((v.val+2 : ℕ):ℂ)) := eval_far v
    have hg : ((v.val+2 : ℕ):ℂ)≠0 := by exact_mod_cast (by omega : v.val+2≠0)
    have hLegal (l : Fin 60) (hn : j22 l≠j22 s) :
        foreignFar (((v.val+2 : ℕ):ℂ)) (schedule (j22 l)) := by
      have hh := legal22 s l hn
      rw [he] at hh
      exact hh.2
    have hh := actual_flat_rows schedule primaryColor secondaryColor 0 ownerAxis
      (bothMiddle U Y) z fullAxis center j22 j23 s
      (fun l => (hown l).trans (hown s).symm)
      (fun l => (hfull l).trans (hfull s).symm)
      (fun l => (hC l).trans (hC s).symm)
      (fun l => (hsucc l).trans (hfull s).symm)
      F hF Ws hK _ hg he
      (fun l => (hA l).trans (hA s).symm)
      (fun l => (hB l).trans (hB s).symm) hLegal t
    rwa [hB s,both22] at hh

theorem pri_actual_at_third (z : ListOf R 185) (U Y : RM) (F : Matrix (Fin 100) (Fin 39) ℂ)
    (Wp : Matrix (Fin 20) (Fin 60) ℂ)
    (hF : QuotientSplit (labels (bothMiddle U Y) j24) F)
    (hK : Wp*(labels (bothMiddle U Y) j23*F)=0) (hW : ∀ i, Wp i priNear=0)
    (t : Fin 21) :
    box (Pi.single 0 1) (middleRow U Y Wp 0 (.inr (.inl t)))
      (z (source (.inr (.inl t)))) ∈
      splitActual ownerAxis (bothMiddle U Y) z fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor) := by
  have hLegal (l : Fin 60) (hn : j23 l≠j23 priParity) : parityKindLegal (schedule (j23 l)) := by
    exact parity_legal23 _ _ pri_kind_parity hn
  have hA : primaryColor (j23 priParity)=Pi.single 0 1 := by
    rw [colorA_eq,own23,show nxt (23:Owners) 2=0 by decide]
  have hh := actual_primary_parity schedule primaryColor secondaryColor 0 ownerAxis
    (bothMiddle U Y) z fullAxis center j23 j24 priParity
    (fun l => by rw [own_eq,own_eq,own23,own23])
    (fun l => by rw [full_eq,full_eq,own23,own23])
    (fun l => by rw [ctr_eq,ctr_eq,own23,own23])
    (fun l => by rw [own_eq,full_eq,own24,own23]; rfl)
    F hF Wp hK (fun i l he => by rw [(unique23 l).1 he]; exact hW i) pri_kind_parity
    (fun l => by rw [colorA_eq,colorA_eq,own23,own23])
    (fun l => by rw [colorB_eq,colorB_eq,own23,own23])
    hLegal t
  rwa [hA,both23] at hh

theorem sec_actual_at_third (z : ListOf R 185) (U Y : RM) (F : Matrix (Fin 100) (Fin 40) ℂ)
    (w : Fin 60 → ℂ)
    (hF : QuotientSplit (labels (bothMiddle U Y) j23) F)
    (hK : vecMul w (labels (bothMiddle U Y) j22*F)=0) (hW : w near=1)
    (t : Fin 2) :
    box (Pi.single 0 1) (middleRow U Y 0 0 (.inr (.inr t)))
      (z (source (.inr (.inr t)))) ∈
      splitActual ownerAxis (bothMiddle U Y) z fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor) := by
  have hLegal (l : Fin 60) (hn : j22 l≠j22 secParity) : parityKindLegal (schedule (j22 l)) := by
    exact parity_legal22 _ _ sec_kind_parity hn
  have hB : secondaryColor (j22 secParity)=Pi.single 0 1 := by
    rw [colorB_eq,own22,show nxt (22:Owners) 3=0 by decide]
  change box (Pi.single 0 1) ((secFrame*Y) t) (z (j22 secParity)) ∈ _
  rw [sec_frame_row]
  by_cases ht : t=0
  · rw [if_pos ht]
    have hh := actual_secondary_parity schedule primaryColor secondaryColor 0 ownerAxis
      (bothMiddle U Y) z fullAxis center j22 j23 secParity near
      (fun l => by rw [own_eq,own_eq,own22,own22])
      (fun l => by rw [full_eq,full_eq,own22,own22])
      (fun l => by rw [ctr_eq,ctr_eq,own22,own22])
      (fun l => by rw [own_eq,full_eq,own23,own22]; rfl)
      F hF w hK hW unique22 sec_kind_parity
      (fun l => by rw [colorA_eq,colorA_eq,own22,own22])
      (fun l => by rw [colorB_eq,colorB_eq,own22,own22])
      hLegal
    rw [hB] at hh
    have hy : (bothMiddle U Y) (j22 near)=Y near := congrFun (both22 U Y) near
    rwa [hy] at hh
  · rw [if_neg ht]
    have hh := ordinary_actual schedule primaryColor secondaryColor 0 ownerAxis
      (bothMiddle U Y) z fullAxis center (j22 secParity) (Pi.single 0 1)
    have hy : (bothMiddle U Y) (j22 secParity)=Y secParity := congrFun (both22 U Y) secParity
    rwa [hy] at hh

/-- The exact g=0 marks realize all 968 primary core rows and simultaneously
preserve the earlier 128 projected rank conditions. No CUBEROOT lemma is used
at this representative, because the 44 evaluations fit in distinct core slots.
The old physical rows are also transported to the enlarged third tuple. -/
theorem g0_core_old_1096_physical :
    ∃ (U Y : RM) (Fp : Matrix (Fin 100) (Fin 39) ℂ) (Fs : Matrix (Fin 100) (Fin 40) ℂ)
      (Wp Ws : Matrix (Fin 20) (Fin 60) ℂ) (C : Fin 44 → Matrix (Fin 21) (Fin 60) ℂ),
    QuotientSplit (labels (bothMiddle U Y) j24) Fp ∧
    QuotientSplit (labels (bothMiddle U Y) j23) Fs ∧
    QuotientSplit (labels (bothMiddle U Y) j0) (coordProj 60 40) ∧
    QuotientSplit (labels coreThird receiverThird) (coordProj 121 64) ∧
    (∀ i : Fin 44, ∀ t : Fin 22,
      box (Pi.single 0 1) (coreMiddle U C i t) (coreThird (j23 (coreEval i))) ∈
      splitActual ownerAxis (bothMiddle U Y) coreThird fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor)) ∧
    (∀ t : ActiveTag,
      box (Pi.single 0 1) (middleRow U Y Wp Ws t) (coreThird (source t)) ∈
        splitActual ownerAxis (bothMiddle U Y) coreThird fullAxis center
          (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor)) ∧
    Function.Surjective (Matrix.of fun (i : ActiveTag ⊕ (Fin 44 × Fin 22)) c =>
      Sum.elim (fun t => oldGrid U Y Wp Ws t c) (fun t => coreGrid U C t c) i).mulVec := by
  obtain ⟨Fp,U,Wp,C,hFp,_,hU,hUQ,hWp,hPn,hC,hP,hCRank⟩ := realize_owner23_with_core
  obtain ⟨Fs,Y,Ws,w,hFs,_,hWs,hWk,hWn,hPar,hSat⟩ := realize_owner22 U hU hUQ _ hP
  have hpF : QuotientSplit (labels (bothMiddle U Y) j24) Fp := by rwa [both24]
  have hsF : QuotientSplit (labels (bothMiddle U Y) j23) Fs := by rwa [both23]
  have hpK : ∀ i, C i*(labels (bothMiddle U Y) j23*Fp)=0 := by rwa [both23]
  refine ⟨U,Y,Fp,Fs,Wp,Ws,C,hpF,hsF,?_,?_,physical_core U Y Fp C hpF hpK,?_,?_⟩
  · rw [both0]
    exact representative_middle_quotient
  · rw [core_third_head]
    exact ⟨coordHead_kill 121 64,⟨takeBy (tailIdx 121 64),coordProj_lift 121 64⟩,
      ⟨(coordHead 121 64)ᵀ,takeBy (tailIdx 121 64),coord_split_matrix 121 64⟩⟩
  · have hp : Wp*(labels (bothMiddle U Y) j23*Fp)=0 := by rwa [both23]
    have hs : Ws*(labels (bothMiddle U Y) j22*Fs)=0 := by rwa [both22]
    have hsk : vecMul w (labels (bothMiddle U Y) j22*Fs)=0 := by rwa [both22]
    intro t
    rcases t with ⟨i,t⟩ | (t | t)
    · exact sat_actual_at_third coreThird U Y Fs Ws hsF hs i t
    · exact pri_actual_at_third coreThird U Y Fp Wp hpF hp hPn t
    · exact sec_actual_at_third coreThird U Y Fs w hsF hsk hWn t
  · have hOldRank : Function.Surjective (oldGrid U Y Wp Ws).mulVec := by
      simp only [oldGrid,core_third_old]
      exact projection_rank U Y Wp Ws hPar hSat
    exact merge_disjoint_rows (oldGrid U Y Wp Ws) (coreGrid U C) (fun c => c.2.val<14)
      (oldGrid_low U Y Wp Ws) (coreGrid_high U C) hOldRank (coreGrid_rank U C hCRank)

#print axioms g0_core_old_1096_physical
end
end BraidRepPrimaryCoreAudit
