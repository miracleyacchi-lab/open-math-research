import BraidRepFlatMany

open scoped Topology BigOperators
open Matrix Filter RectangularH3.Packet RectangularH3.SmallWide.Split153
open BraidNearFrameAudit BraidNearAudit BraidConcreteAudit BraidFarAudit BraidValidityAudit

namespace BraidRepSharedParityAudit
open BraidRep25Audit BraidRepLegalAudit BraidRepNearActualAudit BraidRepFlatManyAudit
open BraidCoordinateQuotientAudit BraidNearRealizeAudit BraidFlatManyAudit
open BraidParityAudit BraidKernelPartialAudit
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

def owner24Rows : Matrix (Fin 61) (Fin 100) ℂ := takeBy (tailIdx 39 61)

theorem owner24_surj : Function.Surjective owner24Rows.mulVec := takeBy_surj (tailIdx 39 61)

theorem owner24_project : farRank (owner24Rows*coordProj 60 40) := by
  intro _
  let L := takeBy (tailIdx 21 40)
  refine ⟨L,?_⟩
  have hL : L*owner24Rows=(coordProj 60 40)ᵀ := by
    ext i j
    change ((takeBy (tailIdx 21 40)).mulVec (owner24Rows.col j)) i=_
    rw [takeBy_mulVec]
    have hi : tailIdx 39 61 (tailIdx 21 40 i)=tailIdx 60 40 i := by
      apply Fin.ext
      change 39+(21+i.val)=60+i.val
      omega
    simp [owner24Rows,takeBy,coordProj,hi]
  rw [←Matrix.mul_assoc,hL]
  exact coordProj_lift _ _

def priParity : Fin 60 := 44
def priNear : Fin 60 := 45
def secParity : Fin 60 := 48

def priKeep (s : Fin 60) : Bool := isCore (schedule (j23 s))

def corePlus : Fin 21 ↪ Fin 60 := ⟨fun i => ⟨if i.val=20 then 45 else i.val,by
  have hi := i.isLt
  split_ifs <;> omega⟩,by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change (if i.val=20 then 45 else i.val)=(if j.val=20 then 45 else j.val) at hh
  have hi := i.isLt
  have hj := j.isLt
  split_ifs at hh <;> omega⟩

def priCore : Fin 20 ↪ Fin 60 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩

theorem corePlus_castSucc (i : Fin 20) : corePlus i.castSucc=priCore i := by
  apply Fin.ext
  change (if i.val=20 then 45 else i.val)=i.val
  rw [if_neg (Nat.ne_of_lt i.isLt)]

theorem corePlus_last : corePlus (Fin.last 20)=priNear := rfl

theorem pri_core_kept (i : Fin 20) : priKeep (priCore i)=true := by
  let L : (Σ g : Owners, Fin (M g)) → Bool := fun v => isCore (localKind v.1 v.2)
  change L (roster.symm (roster ⟨23,Fin.cast (by decide : M 23=60).symm (priCore i)⟩))=true
  rw [roster.symm_apply_apply]
  have hp : p 23=44 := by decide
  have hlt : i.val<44 := by have hi := i.isLt; omega
  simp [L,localKind,priCore,hp,hlt,isCore]

theorem pri_kind_parity : schedule (j23 priParity)=.parity := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun v => localKind v.1 v.2
  change L (roster.symm (roster ⟨23,Fin.cast (by decide : M 23=60).symm priParity⟩))=_
  rw [roster.symm_apply_apply]
  have hp : p 23=44 := by decide
  have hu : parity 23=1 := by decide
  simp [L,localKind,priParity,hp,hu]

theorem pri_kind_near : schedule (j23 priNear)=.near := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun v => localKind v.1 v.2
  change L (roster.symm (roster ⟨23,Fin.cast (by decide : M 23=60).symm priNear⟩))=_
  rw [roster.symm_apply_apply]
  have hp : p 23=44 := by decide
  have hu : parity 23=1 := by decide
  simp [L,localKind,priNear,hp,hu]

theorem sec_kind_parity : schedule (j22 secParity)=.parity := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun v => localKind v.1 v.2
  change L (roster.symm (roster ⟨22,Fin.cast (by decide : M 22=60).symm secParity⟩))=_
  rw [roster.symm_apply_apply]
  have hp : p 22=48 := by decide
  have hu : parity 22=1 := by decide
  simp [L,localKind,secParity,hp,hu]

/-- Primary bank: each of twenty prescribed kernel vectors vanishes at the
near label and agrees with one unit on the fixed surviving core. -/
theorem masked_parity_bank (Z : Matrix (Fin 60) (Fin 39) ℂ) (hZ : Spark Z) :
    ∃ W : Matrix (Fin 20) (Fin 60) ℂ, W*Z=0 ∧
      (∀ i, W i priNear=0) ∧
      ∀ i j, W i (priCore j)=if i=j then 1 else 0 := by
  classical
  obtain ⟨X,hX,hU⟩ := kernel_frame_on_core (d:=21) Z hZ (by decide) corePlus
  let W : Matrix (Fin 20) (Fin 60) ℂ := X.submatrix Fin.castSucc id
  refine ⟨W,?_,?_,?_⟩
  · ext i j
    change (X*Z) i.castSucc j=0
    rw [hX]
    rfl
  · intro i
    have hh := hU i.castSucc (Fin.last 20)
    simpa only [W,Matrix.submatrix_apply,id,corePlus_last,Fin.castSucc_ne_last,if_false] using hh
  · intro i j
    have hh := hU i.castSucc j.castSucc
    simpa only [W,Matrix.submatrix_apply,id,corePlus_castSucc,Fin.castSucc_inj] using hh

/-- Owner23 is fixed first. Its actual receiving projection has both the
special parity bank and the full row rank needed by owner22's second step. -/
theorem realize_owner23 :
    ∃ (F : Matrix (Fin 100) (Fin 39) ℂ) (Y : Matrix (Fin 60) (Fin 100) ℂ)
      (W : Matrix (Fin 20) (Fin 60) ℂ),
      QuotientSplit owner24Rows F ∧ Spark (Y*F) ∧ Function.Surjective Y.mulVec ∧
      farRank (Y*coordProj 60 40) ∧ W*(Y*F)=0 ∧ (∀ i, W i priNear=0) ∧
      Function.Surjective ((nearFrame priKeep priParity W)*(Y*coordProj 60 40)).mulVec := by
  classical
  let weight (Z : Matrix (Fin 60) (Fin 39) ℂ) : Matrix (Fin 20) (Fin 60) ℂ :=
    if h : Spark Z then Classical.choose (masked_parity_bank Z h) else 0
  have hw (Z : Matrix (Fin 60) (Fin 39) ℂ) (h : Spark Z) :
      weight Z*Z=0 ∧ (∀ i, weight Z i priNear=0) ∧
      ∀ i j, weight Z i (priCore j)=if i=j then 1 else 0 := by
    simpa only [weight,dif_pos h] using Classical.choose_spec (masked_parity_bank Z h)
  let B : Unit → Matrix (Fin 0) (Fin 40) ℂ := fun _ => 0
  let A := fun Z (_ : Unit) => nearFrame priKeep priParity (weight Z)
  have hB : ∀ i, Function.Surjective (B i).mulVec :=
    fun _ _ => ⟨0,funext fun x => Fin.elim0 x⟩
  have hA : ∀ Z, Spark Z → ∀ i, Function.Surjective (A Z i).mulVec := by
    intro Z helper i
    exact near_frame_surj priKeep priParity priCore pri_core_kept
      (by unfold priKeep; rw [pri_kind_parity]; rfl) _ (hw Z helper).2.2
  obtain ⟨F,Y,hF,hSpark,hY,hYQ,hSlot⟩ :=
    active_step B A hB hA (fun _ => by decide) (by decide)
      owner24Rows (coordProj 60 40) owner24_surj owner24_project (by decide)
  refine ⟨F,Y,weight (Y*F),hF,hSpark,hY,hYQ,(hw _ hSpark).1,(hw _ hSpark).2.1,?_⟩
  intro v
  obtain ⟨x,hx⟩ := hSlot () (Sum.elim Fin.elim0 v)
  refine ⟨x,funext fun j => ?_⟩
  have hz := congrFun hx (Sum.inr j)
  rw [stackRows_mulVec] at hz
  exact hz

def secFrame : Matrix (Fin 2) (Fin 60) ℂ :=
  takeBy ⟨fun i => if i=0 then near else secParity, by decide⟩

def pRows : Option (Fin 5) → ℕ
  | none => 21
  | some _ => 0

def sRows : Option (Fin 5) → ℕ
  | none => 2
  | some _ => 21

def secKeep (l : Fin 60) : Bool := nearKeep (schedule (j22 l))

/-- Second actual step: the incoming primary bank is nonempty at parity,
but all five old one-donor checks remain simultaneously in the same tuple. -/
theorem realize_owner22 (U : Matrix (Fin 60) (Fin 100) ℂ)
    (hu : Function.Surjective U.mulVec) (hU : farRank (U*coordProj 60 40))
    (P : Matrix (Fin 21) (Fin 40) ℂ) (hP : Function.Surjective P.mulVec) :
    ∃ (F : Matrix (Fin 100) (Fin 40) ℂ) (Y : Matrix (Fin 60) (Fin 100) ℂ)
      (W : Matrix (Fin 20) (Fin 60) ℂ) (w : Fin 60 → ℂ),
      QuotientSplit U F ∧ Spark (Y*F) ∧ W*(Y*F)=0 ∧ vecMul w (Y*F)=0 ∧ w near=1 ∧
      Function.Surjective (stackRows P (secFrame*(Y*coordProj 60 40))).mulVec ∧
      ∀ i, Function.Surjective ((nearFrame secKeep (evalFive i) W)*(Y*coordProj 60 40)).mulVec := by
  classical
  let weight (Z : Matrix (Fin 60) (Fin 40) ℂ) : Matrix (Fin 20) (Fin 60) ℂ :=
    if h : Spark Z then Classical.choose (kernel_frame_on_core Z h (by decide) firstCore) else 0
  have hw (Z : Matrix (Fin 60) (Fin 40) ℂ) (h : Spark Z) :
      weight Z*Z=0 ∧ ∀ i j, weight Z i (firstCore j)=if i=j then 1 else 0 := by
    simpa only [weight,dif_pos h] using
      Classical.choose_spec (kernel_frame_on_core Z h (by decide) firstCore)
  let B : (i : Option (Fin 5)) → Matrix (Fin (pRows i)) (Fin 40) ℂ
    | none => P
    | some _ => 0
  let A : Matrix (Fin 60) (Fin 40) ℂ → (i : Option (Fin 5)) →
      Matrix (Fin (sRows i)) (Fin 60) ℂ := fun Z i => match i with
    | none => secFrame
    | some i => nearFrame secKeep (evalFive i) (weight Z)
  have hB : ∀ i, Function.Surjective (B i).mulVec := by
    intro i
    cases i with
    | none => exact hP
    | some _ => exact fun _ => ⟨0,funext fun x => Fin.elim0 x⟩
  have hA : ∀ Z, Spark Z → ∀ i, Function.Surjective (A Z i).mulVec := by
    intro Z hZ i
    cases i with
    | none => exact takeBy_surj _
    | some i =>
      exact near_frame_surj secKeep _ firstCore first_core_kept (keep_false i) _ (hw _ hZ).2
  have cap : ∀ i, pRows i+sRows i≤40 := by
    intro i
    cases i with
    | none => decide
    | some i =>
      change 0+21≤40
      decide
  obtain ⟨F,Y,hF,hSpark,_,_,hSlot⟩ :=
    active_step B A hB hA cap (by decide) U (coordProj 60 40) hu hU (by decide)
  let e : Fin 1 ↪ Fin 60 := ⟨fun _ => near,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨w,hwk,hwn⟩ := kernel_partial_assignment (d:=20) (Y*F) hSpark (by decide)
    e (by decide) (fun _ => 1)
  refine ⟨F,Y,weight (Y*F),w,hF,hSpark,(hw _ hSpark).1,hwk,hwn 0,hSlot none,?_⟩
  intro i v
  obtain ⟨x,hx⟩ := hSlot (some i) (Sum.elim Fin.elim0 v)
  refine ⟨x,funext fun j => ?_⟩
  have hz := congrFun hx (Sum.inr j)
  rw [stackRows_mulVec] at hz
  exact hz

#print axioms realize_owner23
#print axioms realize_owner22
end
end BraidRepSharedParityAudit

namespace BraidParityReadbackAudit
open BraidParityAudit
noncomputable section

theorem ordinary_actual {a b c r : ℕ}
    (P : Fin r → Kind a) (A B : ListOf r a) (k₀ : Fin a)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ) (i : Fin r) (v : Coords a) :
    box v (y i) (z i) ∈ splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) := by
  let s₀ : Fin r → ℂ := fun _ => 0
  let p₀ : Plan Unit x f s₀ := ⟨fun _ => i,fun _ => i,fun _ => rfl,fun _ => rfl,fun _ => Or.inl rfl⟩
  have hFront : front x y z f s₀ p₀ ≤
      splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) :=
    front_splitActual x y z f center _ _ s₀ p₀
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => Or.inl rfl)
  have hBase : tangentRows x y z ≤ front x y z f s₀ p₀ := le_sup_left
  exact hFront (hBase (first_mem x y z i v))

theorem actual_primary_parity {a b c r m s d : ℕ}
    (P : Fin r → Kind a) (A B : ListOf r a) (k₀ : Fin a)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ) (j : Fin m → Fin r) (u : Fin s → Fin r) (v : Fin m)
    (ho : ∀ l, x (j l)=x (j v)) (hf : ∀ l, f (j l)=f (j v))
    (hc : ∀ l, center (j l)=center (j v)) (hu : ∀ l, x (u l)=f (j v))
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (q : QuotientSplit (labels y u) F)
    (W : Matrix (Fin d) (Fin m) ℂ) (hw : W*(labels y j*F)=0)
    (hNear : ∀ i l, P (j l)=.near → W i l=0)
    (he : P (j v)=.parity)
    (hA : ∀ l, A (j l)=A (j v)) (hB : ∀ l, B (j l)=B (j v))
    (hl : ∀ l, j l≠j v → parityKindLegal (P (j l))) :
    ∀ t : Fin (d+1),
      box (A (j v)) ((nearFrame (fun l => isCore (P (j l))) v W * labels y j) t) (z (j v)) ∈
        splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) := by
  classical
  intro t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · have hOrd : (nearFrame (fun l => isCore (P (j l))) v W * labels y j) (Fin.last d) = y (j v) := by
      funext u₀
      simp [nearFrame,labels,Matrix.mul_apply,ite_mul]
    rw [hOrd]
    exact ordinary_actual P A B k₀ x y z f center (j v) _
  · have hw' : vecMul (W i) (labels y j*F)=0 := by
      funext l
      have hh := congrFun (congrFun hw i) l
      simpa only [Matrix.mul_apply_eq_vecMul,Matrix.zero_apply,Pi.zero_apply] using hh
    have hrow := scheduled_original_parity P A B k₀ x y z f center (j v) j u ho hf hc hu
      F q (W i) hw' he hA hB hl false (fun _ => hNear i)
    have hrewrite :
        (∑ l, box (fun k => W i l * parityKindValue false (A (j v) k) (B (j v) k) (P (j l)))
          (y (j l)) (z (j v))) =
        box (A (j v)) ((nearFrame (fun l => isCore (P (j l))) v W * labels y j)
          i.castSucc) (z (j v)) := by
      funext z₀
      rw [Finset.sum_apply]
      simp only [box,nearFrame,Matrix.mul_apply,Matrix.of_apply,
        Fin.lastCases_castSucc,labels,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hr (K : Kind a) (x₀ α β y₀ z₁ : ℂ) :
          x₀ * parityKindValue false α β K * (y₀ * z₁) =
            α * ((if isCore K then x₀ else 0) * y₀ * z₁) := by
        cases K <;> simp [parityKindValue,isCore]
        ring
      exact hr (P (j l)) (W i l) _ _ _ _
    rwa [hrewrite] at hrow

theorem actual_secondary_parity {a b c r m s : ℕ}
    (P : Fin r → Kind a) (A B : ListOf r a) (k₀ : Fin a)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ) (j : Fin m → Fin r) (u : Fin s → Fin r) (v n : Fin m)
    (ho : ∀ l, x (j l)=x (j v)) (hf : ∀ l, f (j l)=f (j v))
    (hc : ∀ l, center (j l)=center (j v)) (hu : ∀ l, x (u l)=f (j v))
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (q : QuotientSplit (labels y u) F)
    (w : Fin m → ℂ) (hw : vecMul w (labels y j*F)=0)
    (hn : w n=1) (hnKind : ∀ l, P (j l)=.near ↔ l=n)
    (he : P (j v)=.parity)
    (hA : ∀ l, A (j l)=A (j v)) (hB : ∀ l, B (j l)=B (j v))
    (hl : ∀ l, j l≠j v → parityKindLegal (P (j l))) :
    box (B (j v)) (y (j n)) (z (j v)) ∈
      splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) := by
  classical
  have hrow := scheduled_original_parity P A B k₀ x y z f center (j v) j u ho hf hc hu
    F q w hw he hA hB hl true (by intro heq; cases heq)
  have hrewrite :
      (∑ l, box (fun k => w l * parityKindValue true (A (j v) k) (B (j v) k) (P (j l)))
        (y (j l)) (z (j v))) = box (B (j v)) (y (j n)) (z (j v)) := by
    rw [Finset.sum_eq_single n]
    · simp [(hnKind n).2 rfl,hn,parityKindValue]
    · intro i _ hne
      have hnot := fun h => hne ((hnKind i).1 h)
      have hzero (K : Kind a) (h : K≠.near) (α β : ℂ) : parityKindValue true α β K=0 := by
        cases K <;> simp_all [parityKindValue]
      funext t
      simp [box,hzero _ hnot]
    · simp
  rwa [hrewrite] at hrow

#print axioms actual_primary_parity
#print axioms actual_secondary_parity
end
end BraidParityReadbackAudit

namespace BraidRepParityActualAudit
open BraidRep25Audit BraidRepLegalAudit BraidRepNearActualAudit BraidRepFlatManyAudit
open BraidCoordinateQuotientAudit BraidNearRealizeAudit BraidFlatManyAudit
open BraidParityAudit BraidRepSharedParityAudit BraidParityReadbackAudit
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

abbrev RM := Matrix (Fin 60) (Fin 100) ℂ
def bothLocal (U Y : RM) (p : Σ g : Owners, Fin (M g)) : Coords 100 :=
  if h : p.1=23 then U (Fin.cast ((congrArg M h).trans (by decide)) p.2) else midLocal Y p

def bothMiddle (U Y : RM) : ListOf R 100 := bothLocal U Y ∘ roster.symm

theorem both22 (U Y : RM) : labels (bothMiddle U Y) j22=Y := by
  ext i j
  change bothLocal U Y (roster.symm (roster ⟨22,Fin.cast (by decide : M 22=60).symm i⟩)) j=Y i j
  rw [roster.symm_apply_apply]
  simp [bothLocal,midLocal]

theorem both23 (U Y : RM) : labels (bothMiddle U Y) j23=U := by
  ext i j
  change bothLocal U Y (roster.symm (roster ⟨23,Fin.cast (by decide : M 23=60).symm i⟩)) j=U i j
  rw [roster.symm_apply_apply]
  simp [bothLocal]

theorem both24 (U Y : RM) : labels (bothMiddle U Y) j24=owner24Rows := by
  ext i j
  change bothLocal U Y (roster.symm (roster ⟨24,Fin.cast (by decide : M 24=61).symm i⟩)) j=owner24Rows i j
  rw [roster.symm_apply_apply]
  simp [bothLocal,midLocal,owner24Rows]

theorem both0 (U Y : RM) : labels (bothMiddle U Y) j0=coordHead 60 40 := by
  ext i j
  change bothLocal U Y (roster.symm (roster ⟨0,Fin.cast (by decide : M 0=60).symm i⟩)) j=coordHead 60 40 i j
  rw [roster.symm_apply_apply]
  simp [bothLocal,midLocal]

def owner (i : Fin R) : Owners := (roster.symm i).1
theorem own0 (i : Fin 60) : owner (j0 i)=0 := by simp [owner,j0]
theorem own24 (i : Fin 61) : owner (j24 i)=24 := by simp [owner,j24]
theorem own23 (i : Fin 60) : owner (j23 i)=23 := by simp [owner,j23]
theorem own22 (i : Fin 60) : owner (j22 i)=22 := by simp [owner,j22]

def parityThird : ListOf R 185 := fun j =>
  if j=j23 priParity ∨ j=j22 secParity then Pi.single (tailIdx 121 64 11) 1
  else thirdFive j

theorem parityThird_special {j : Fin R} (h : j=j23 priParity ∨ j=j22 secParity) :
    vecMul (parityThird j) (coordProj 121 64) = Pi.single (11 : Fin 64) 1 := by
  rw [parityThird,if_pos h,show coordProj 121 64=(takeBy (tailIdx 121 64))ᵀ from rfl,Matrix.vecMul_transpose]
  funext j
  rw [takeBy_mulVec]
  simp [Pi.single_apply,(tailIdx 121 64).injective.eq_iff]

theorem parityThird_head : labels parityThird receiverThird=coordHead 121 64 := by
  rw [←third_five_head]
  ext i j
  change parityThird (receiverThird i) j=thirdFive (receiverThird i) j
  have ho : owner (receiverThird i)=0 ∨ owner (receiverThird i)=24 := by
    unfold receiverThird
    cases (finSumFinEquiv (m:=60) (n:=61)).symm i with
    | inl u => exact Or.inl (own0 u)
    | inr u => exact Or.inr (own24 u)
  have h : ¬(receiverThird i=j23 priParity ∨ receiverThird i=j22 secParity) := by
    rintro (h | h)
    · rw [h,own23] at ho
      exact ho.elim (by decide) (by decide)
    · rw [h,own22] at ho
      exact ho.elim (by decide) (by decide)
  simp [parityThird,h]

theorem parityThird_five (i : Fin 5) : parityThird (j22 (evalFive i))=thirdFive (j22 (evalFive i)) := by
  have h : ¬(j22 (evalFive i)=j23 priParity ∨ j22 (evalFive i)=j22 secParity) := by
    rintro (h | h)
    · have ho := congrArg owner h
      rw [own22,own23] at ho
      exact (by decide : (22 : Owners)≠23) ho
    · have h' := congrArg Fin.val (j22_inj h)
      change (if i.val=0 then 49 else 55+i.val)=48 at h'
      split_ifs at h' <;> omega
  simp [parityThird,h]

theorem local_near_unique (i : Owners) (l : Fin (M i)) :
    localKind i l=.near ↔ l.val=p i+parity i := by
  unfold localKind
  dsimp only
  split_ifs
  all_goals simp_all
  all_goals omega

theorem unique22 (i : Fin 60) : schedule (j22 i)=.near ↔ i=near := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun v => localKind v.1 v.2
  change L (roster.symm (roster ⟨22,Fin.cast (by decide : M 22=60).symm i⟩))=.near ↔ i=near
  rw [roster.symm_apply_apply]
  change localKind 22 _=.near ↔ i=near
  rw [local_near_unique,Fin.val_cast,show p 22+parity 22=49 by decide]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem unique23 (i : Fin 60) : schedule (j23 i)=.near ↔ i=priNear := by
  let L : (Σ g : Owners, Fin (M g)) → Kind 25 := fun v => localKind v.1 v.2
  change L (roster.symm (roster ⟨23,Fin.cast (by decide : M 23=60).symm i⟩))=.near ↔ i=priNear
  rw [roster.symm_apply_apply]
  change localKind 23 _=.near ↔ i=priNear
  rw [local_near_unique,Fin.val_cast,show p 23+parity 23=45 by decide]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem legal23 (v l : Fin 60) (hn : j23 l≠j23 v) :
    LegalPair (schedule (j23 v)) (schedule (j23 l)) := by
  unfold j23
  apply schedule_legal
  intro hh
  apply hn
  unfold j23
  exact congrArg (fun z : Fin (M 23) => roster ⟨23,z⟩) hh

theorem parity_legal23 (v l : Fin 60) (he : schedule (j23 v)=.parity) (hn : j23 l≠j23 v) :
    parityKindLegal (schedule (j23 l)) := by
  have hh := legal23 v l hn
  rw [he] at hh
  exact hh

theorem parity_legal22 (v l : Fin 60) (he : schedule (j22 v)=.parity) (hn : j22 l≠j22 v) :
    parityKindLegal (schedule (j22 l)) := by
  have hh := legal22 v l hn
  rw [he] at hh
  exact hh

theorem own_eq (l : Fin R) : ownerAxis l=Pi.single (owner l) 1 := rfl
theorem full_eq (l : Fin R) : fullAxis l=Pi.single (nxt (owner l) 1) 1 := rfl
theorem ctr_eq (l : Fin R) : center l=((owner l).val+1 : ℕ) := rfl
theorem colorA_eq (l : Fin R) : primaryColor l=Pi.single (nxt (owner l) 2) 1 := rfl
theorem colorB_eq (l : Fin R) : secondaryColor l=Pi.single (nxt (owner l) 3) 1 := rfl

theorem sec_frame_row (Y : RM) (i : Fin 2) :
    (secFrame*Y) i = Y (if i=0 then near else secParity) := by
  funext j
  change (secFrame.mulVec (Y.col j)) i=_
  rw [secFrame,takeBy_mulVec]
  rfl

theorem proj_nearFrame {m d : ℕ} (keep : Fin m → Bool) (e : Fin m)
    (W : Matrix (Fin d) (Fin m) ℂ) (Y : Matrix (Fin m) (Fin 100) ℂ)
    (t : Fin (d+1)) (k : Fin 40) :
    vecMul ((nearFrame keep e W*Y) t) (coordProj 60 40) k =
      (nearFrame keep e W*(Y*coordProj 60 40)) t k := by
  rw [←Matrix.mul_apply_eq_vecMul,Matrix.mul_assoc]

theorem proj_secFrame (Y : RM) (t : Fin 2) (k : Fin 40) :
    vecMul ((secFrame*Y) t) (coordProj 60 40) k =
      (secFrame*(Y*coordProj 60 40)) t k := by
  rw [←Matrix.mul_apply_eq_vecMul,Matrix.mul_assoc]

end
end BraidRepParityActualAudit

namespace BraidRepParityActualAudit
open BraidRep25Audit BraidRepLegalAudit BraidRepNearActualAudit BraidRepFlatManyAudit
open BraidCoordinateQuotientAudit BraidNearRealizeAudit BraidFlatManyAudit
open BraidParityAudit BraidRepSharedParityAudit BraidParityReadbackAudit
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

abbrev ParTag := Fin 21 ⊕ Fin 2
abbrev ActiveTag := (Fin 5 × Fin 21) ⊕ ParTag

def source (t : ActiveTag) : Fin R := match t with
  | .inl (i,_) => j22 (evalFive i)
  | .inr (.inl _) => j23 priParity
  | .inr (.inr _) => j22 secParity

def middleRow (U Y : RM) (Wp Ws : Matrix (Fin 20) (Fin 60) ℂ) (t : ActiveTag) : Coords 100 :=
  match t with
  | .inl (i,j) => (nearFrame secKeep (evalFive i) Ws*Y) j
  | .inr (.inl j) => (nearFrame priKeep priParity Wp*U) j
  | .inr (.inr j) => (secFrame*Y) j

def lane (i : Option (Fin 5)) : Fin 64 := match i with
  | none => 11
  | some j => slots j

theorem lane_inj : Function.Injective lane := by decide

def rowGroups : ActiveTag ≃ Σ i : Option (Fin 5), (Fin (pRows i) ⊕ Fin (sRows i)) where
  toFun
    | .inl (i,t) => ⟨some i,Sum.inr t⟩
    | .inr t => ⟨none,t⟩
  invFun
    | ⟨none,t⟩ => Sum.inr t
    | ⟨some _,Sum.inl t⟩ => Fin.elim0 t
    | ⟨some i,Sum.inr t⟩ => Sum.inl (i,t)
  left_inv := by intro t; cases t <;> rfl
  right_inv := by
    rintro ⟨i,t⟩
    cases i with
    | none => rfl
    | some i => cases t with
      | inl t => exact Fin.elim0 t
      | inr t => rfl

/-- Coordinate routing adds joint ranks in distinct third slots without
computing any full receiver matrix or minor. -/
theorem independent_slots {ι : Type*} [Fintype ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] {k e : ℕ}
    (A : ∀ i, Matrix (n i) (Fin k) ℂ) (hA : ∀ i, Function.Surjective (A i).mulVec)
    (g : ι ↪ Fin e) :
    Function.Surjective (Matrix.of fun (i : Σ j, n j) (p : Fin k × Fin e) =>
      A i.1 i.2 p.1 * (Pi.single (g i.1) 1 : Coords e) p.2).mulVec := by
  classical
  intro b
  choose x hx using fun i => hA i (fun j => b ⟨i,j⟩)
  let y : Fin k × Fin e → ℂ := fun p =>
    Function.extend g (fun i => x i p.1) (fun _ => 0) p.2
  refine ⟨y,funext fun i => ?_⟩
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type]
  have hf (j : Fin k) : y (j,g i.1)=x i.1 j := g.injective.extend_apply _ _ _
  simp only [Matrix.of_apply,Pi.single_apply,mul_ite,ite_mul,mul_one,mul_zero,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,hf]
  exact congrFun (hx i.1) i.2

theorem projection_rank (U Y : RM) (Wp Ws : Matrix (Fin 20) (Fin 60) ℂ)
    (hP : Function.Surjective
      (stackRows (nearFrame priKeep priParity Wp*(U*coordProj 60 40))
        (secFrame*(Y*coordProj 60 40))).mulVec)
    (hS : ∀ i, Function.Surjective
      (nearFrame secKeep (evalFive i) Ws*(Y*coordProj 60 40)).mulVec) :
    Function.Surjective (Matrix.of fun (t : ActiveTag) (p : Fin 40 × Fin 64) =>
      vecMul (middleRow U Y Wp Ws t) (coordProj 60 40) p.1 *
      vecMul (parityThird (source t)) (coordProj 121 64) p.2).mulVec := by
  let C : (i : Option (Fin 5)) →
      Matrix (Fin (pRows i) ⊕ Fin (sRows i)) (Fin 40) ℂ
    | none => stackRows (nearFrame priKeep priParity Wp*(U*coordProj 60 40))
        (secFrame*(Y*coordProj 60 40))
    | some i => stackRows (0 : Matrix (Fin 0) (Fin 40) ℂ)
        (nearFrame secKeep (evalFive i) Ws*(Y*coordProj 60 40))
  have hC : ∀ i, Function.Surjective (C i).mulVec := by
    intro i
    cases i with
    | none => exact hP
    | some i =>
      intro b
      obtain ⟨x,hx⟩ := hS i (fun j => b (Sum.inr j))
      refine ⟨x,funext fun t => ?_⟩
      change ((stackRows (0 : Matrix (Fin 0) (Fin 40) ℂ)
        (nearFrame secKeep (evalFive i) Ws*(Y*coordProj 60 40))).mulVec x) t=b t
      rw [stackRows_mulVec]
      cases t with
      | inl t => exact Fin.elim0 t
      | inr t => exact congrFun hx t
  have hMass := independent_slots C hC ⟨lane,lane_inj⟩
  intro b
  obtain ⟨v,hv⟩ := hMass (b ∘ rowGroups.symm)
  refine ⟨v,funext fun t => ?_⟩
  have hv' := congrFun hv (rowGroups t)
  change _ = b (rowGroups.symm (rowGroups t)) at hv'
  rw [rowGroups.symm_apply_apply] at hv'
  rw [Matrix.mulVec_apply_eq_sum] at hv' ⊢
  rw [←hv']
  apply Finset.sum_congr rfl
  intro p _
  cases t with
  | inl t =>
    obtain ⟨i,j⟩ := t
    change (vecMul ((nearFrame secKeep (evalFive i) Ws*Y) j) (coordProj 60 40) p.1) *
      vecMul (parityThird (j22 (evalFive i))) (coordProj 121 64) p.2 * v p =
      (nearFrame secKeep (evalFive i) Ws*(Y*coordProj 60 40)) j p.1 *
        (Pi.single (slots i) 1 : Coords 64) p.2 * v p
    rw [proj_nearFrame,parityThird_five,third_five_project]
  | inr t =>
    cases t with
    | inl j =>
      change (vecMul ((nearFrame priKeep priParity Wp*U) j) (coordProj 60 40) p.1) *
        vecMul (parityThird (j23 priParity)) (coordProj 121 64) p.2 * v p =
        (nearFrame priKeep priParity Wp*(U*coordProj 60 40)) j p.1 *
          (Pi.single (11 : Fin 64) 1 : Coords 64) p.2 * v p
      rw [proj_nearFrame,parityThird_special (Or.inl rfl)]
    | inr j =>
      change vecMul ((secFrame*Y) j) (coordProj 60 40) p.1 *
        vecMul (parityThird (j22 secParity)) (coordProj 121 64) p.2 * v p =
        (secFrame*(Y*coordProj 60 40)) j p.1 *
          (Pi.single (11 : Fin 64) 1 : Coords 64) p.2 * v p
      rw [proj_secFrame,parityThird_special (Or.inr rfl)]

#print axioms projection_rank
end
end BraidRepParityActualAudit

namespace BraidRepParityActualAudit
open BraidRep25Audit BraidRepLegalAudit BraidRepNearActualAudit BraidRepFlatManyAudit
open BraidCoordinateQuotientAudit BraidNearRealizeAudit BraidFlatManyAudit
open BraidParityAudit BraidRepSharedParityAudit BraidParityReadbackAudit
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

theorem sat_actual (U Y : RM) (F : Matrix (Fin 100) (Fin 40) ℂ)
    (Ws : Matrix (Fin 20) (Fin 60) ℂ)
    (hF : QuotientSplit (labels (bothMiddle U Y) j23) F)
    (hK : Ws*(labels (bothMiddle U Y) j22*F)=0)
    (i : Fin 5) (t : Fin 21) :
    box (Pi.single 0 1) (middleRow U Y 0 Ws (.inl (i,t))) (parityThird (source (.inl (i,t)))) ∈
      splitActual ownerAxis (bothMiddle U Y) parityThird fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor) := by
  have hown (l : Fin 60) : ownerAxis (j22 l)=Pi.single 22 1 := by rw [own_eq,own22]
  have hsucc (l : Fin 60) : ownerAxis (j23 l)=Pi.single 23 1 := by rw [own_eq,own23]
  have hfull (l : Fin 60) : fullAxis (j22 l)=Pi.single 23 1 := by rw [full_eq,own22]; rfl
  have hC (l : Fin 60) : center (j22 l)=23 := by rw [ctr_eq,own22]; rfl
  have hA (l : Fin 60) : primaryColor (j22 l)=Pi.single 24 1 := by rw [colorA_eq,own22]; rfl
  have hB (l : Fin 60) : secondaryColor (j22 l)=Pi.single 0 1 := by
    rw [colorB_eq,own22,show nxt (22:Owners) 3=0 by decide]
  change box (Pi.single 0 1) ((nearFrame secKeep (evalFive i) Ws*Y) t)
    (parityThird (j22 (evalFive i))) ∈ _
  refine Fin.cases ?_ (fun v => ?_) i
  · rw [eval_zero]
    have hLegal (l : Fin 60) (hn : j22 l≠j22 near) : nearKindLegal (schedule (j22 l)) := by
      let L : (Σ g : Owners, Fin (M g)) → Prop := fun w => nearKindLegal (localKind w.1 w.2)
      change L (roster.symm (roster ⟨22,Fin.cast (by decide : M 22=60).symm l⟩))
      rw [roster.symm_apply_apply]
      exact local22_near_legal l (fun eq => hn (congrArg j22 eq))
    have hh := actual_near_rows schedule primaryColor secondaryColor 0 ownerAxis
      (bothMiddle U Y) parityThird fullAxis center j22 j23 near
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
      (bothMiddle U Y) parityThird fullAxis center j22 j23 s
      (fun l => (hown l).trans (hown s).symm)
      (fun l => (hfull l).trans (hfull s).symm)
      (fun l => (hC l).trans (hC s).symm)
      (fun l => (hsucc l).trans (hfull s).symm)
      F hF Ws hK _ hg he
      (fun l => (hA l).trans (hA s).symm)
      (fun l => (hB l).trans (hB s).symm) hLegal t
    rwa [hB s,both22] at hh

theorem pri_actual (U Y : RM) (F : Matrix (Fin 100) (Fin 39) ℂ)
    (Wp : Matrix (Fin 20) (Fin 60) ℂ)
    (hF : QuotientSplit (labels (bothMiddle U Y) j24) F)
    (hK : Wp*(labels (bothMiddle U Y) j23*F)=0) (hW : ∀ i, Wp i priNear=0)
    (t : Fin 21) :
    box (Pi.single 0 1) (middleRow U Y Wp 0 (.inr (.inl t)))
      (parityThird (source (.inr (.inl t)))) ∈
      splitActual ownerAxis (bothMiddle U Y) parityThird fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor) := by
  have hLegal (l : Fin 60) (hn : j23 l≠j23 priParity) : parityKindLegal (schedule (j23 l)) := by
    exact parity_legal23 _ _ pri_kind_parity hn
  have hA : primaryColor (j23 priParity)=Pi.single 0 1 := by
    rw [colorA_eq,own23,show nxt (23:Owners) 2=0 by decide]
  have hh := actual_primary_parity schedule primaryColor secondaryColor 0 ownerAxis
    (bothMiddle U Y) parityThird fullAxis center j23 j24 priParity
    (fun l => by rw [own_eq,own_eq,own23,own23])
    (fun l => by rw [full_eq,full_eq,own23,own23])
    (fun l => by rw [ctr_eq,ctr_eq,own23,own23])
    (fun l => by rw [own_eq,full_eq,own24,own23]; rfl)
    F hF Wp hK (fun i l he => by rw [(unique23 l).1 he]; exact hW i) pri_kind_parity
    (fun l => by rw [colorA_eq,colorA_eq,own23,own23])
    (fun l => by rw [colorB_eq,colorB_eq,own23,own23])
    hLegal t
  rwa [hA,both23] at hh

theorem sec_actual (U Y : RM) (F : Matrix (Fin 100) (Fin 40) ℂ)
    (w : Fin 60 → ℂ)
    (hF : QuotientSplit (labels (bothMiddle U Y) j23) F)
    (hK : vecMul w (labels (bothMiddle U Y) j22*F)=0) (hW : w near=1)
    (t : Fin 2) :
    box (Pi.single 0 1) (middleRow U Y 0 0 (.inr (.inr t)))
      (parityThird (source (.inr (.inr t)))) ∈
      splitActual ownerAxis (bothMiddle U Y) parityThird fullAxis center
        (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor) := by
  have hLegal (l : Fin 60) (hn : j22 l≠j22 secParity) : parityKindLegal (schedule (j22 l)) := by
    exact parity_legal22 _ _ sec_kind_parity hn
  have hB : secondaryColor (j22 secParity)=Pi.single 0 1 := by
    rw [colorB_eq,own22,show nxt (22:Owners) 3=0 by decide]
  change box (Pi.single 0 1) ((secFrame*Y) t) (parityThird (j22 secParity)) ∈ _
  rw [sec_frame_row]
  by_cases ht : t=0
  · rw [if_pos ht]
    have hh := actual_secondary_parity schedule primaryColor secondaryColor 0 ownerAxis
      (bothMiddle U Y) parityThird fullAxis center j22 j23 secParity near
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
      (bothMiddle U Y) parityThird fullAxis center (j22 secParity) (Pi.single 0 1)
    have hy : (bothMiddle U Y) (j22 secParity)=Y secParity := congrFun (both22 U Y) secParity
    rwa [hy] at hh

/-- One genuine point for the near+flat family and the actual shared parity:
105+21+2 independent rows in the same receiving quotient. -/
theorem g0_shared_parity_128_physical :
    ∃ (U Y : RM) (Fp : Matrix (Fin 100) (Fin 39) ℂ) (Fs : Matrix (Fin 100) (Fin 40) ℂ)
      (Wp Ws : Matrix (Fin 20) (Fin 60) ℂ) (w : Fin 60 → ℂ),
    QuotientSplit (labels (bothMiddle U Y) j24) Fp ∧
    QuotientSplit (labels (bothMiddle U Y) j23) Fs ∧
    QuotientSplit (labels (bothMiddle U Y) j0) (coordProj 60 40) ∧
    QuotientSplit (labels parityThird receiverThird) (coordProj 121 64) ∧
    Wp*(labels (bothMiddle U Y) j23*Fp)=0 ∧
    Ws*(labels (bothMiddle U Y) j22*Fs)=0 ∧
    vecMul w (labels (bothMiddle U Y) j22*Fs)=0 ∧
    (∀ t : ActiveTag,
      box (Pi.single 0 1) (middleRow U Y Wp Ws t) (parityThird (source t)) ∈
        splitActual ownerAxis (bothMiddle U Y) parityThird fullAxis center
          (braidSlope schedule 0) (braidVelocity schedule primaryColor secondaryColor)) ∧
    Function.Surjective (Matrix.of fun (t : ActiveTag) (p : Fin 40 × Fin 64) =>
      vecMul (middleRow U Y Wp Ws t) (coordProj 60 40) p.1 *
      vecMul (parityThird (source t)) (coordProj 121 64) p.2).mulVec := by
  obtain ⟨Fp,U,Wp,hFp,_,hU,hUQ,hwp,hpn,hPB⟩ := realize_owner23
  obtain ⟨Fs,Y,Ws,w,hFs,_,hws,hwk,hwn,hPar,hSat⟩ := realize_owner22 U hU hUQ _ hPB
  have hpF : QuotientSplit (labels (bothMiddle U Y) j24) Fp := by rwa [both24]
  have hsF : QuotientSplit (labels (bothMiddle U Y) j23) Fs := by rwa [both23]
  have hpK : Wp*(labels (bothMiddle U Y) j23*Fp)=0 := by rwa [both23]
  have hsK : Ws*(labels (bothMiddle U Y) j22*Fs)=0 := by rwa [both22]
  have hsK' : vecMul w (labels (bothMiddle U Y) j22*Fs)=0 := by rwa [both22]
  refine ⟨U,Y,Fp,Fs,Wp,Ws,w,hpF,hsF,?_,?_,hpK,hsK,hsK',?_,projection_rank U Y Wp Ws hPar hSat⟩
  · rw [both0]
    exact representative_middle_quotient
  · rw [parityThird_head]
    exact ⟨coordHead_kill 121 64,⟨takeBy (tailIdx 121 64),coordProj_lift 121 64⟩,
      ⟨(coordHead 121 64)ᵀ,takeBy (tailIdx 121 64),coord_split_matrix 121 64⟩⟩
  · intro t
    rcases t with ⟨i,t⟩ | t
    · exact sat_actual U Y Fs Ws hsF hsK i t
    · rcases t with t | t
      · exact pri_actual U Y Fp Wp hpF hpK hpn t
      · exact sec_actual U Y Fs w hsF hsK' hwn t

#print axioms g0_shared_parity_128_physical
end
end BraidRepParityActualAudit
