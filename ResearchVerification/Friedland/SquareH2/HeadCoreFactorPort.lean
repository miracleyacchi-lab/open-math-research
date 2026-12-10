import ResearchVerification.Friedland.SquareH2.HeadCorePackedCheck
import ResearchVerification.Friedland.SquareH2.HeadCoreSupport

/-! Retained common-core factor architecture with small local indices.
No padded global matrix is stored. Original factor coordinates only. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort

open Matrix GroupedCollisionGlue
open scoped BigOperators

structure Data where
  marks : Array ℤ
  pure : Array ℤ

abbrev Axis (q h : ℕ) := (Fin q × Fin 2) ⊕ Fin h
abbrev Point (q a k : ℕ) := (Fin q × Fin a) ⊕ Fin k
abbrev Row (a q h : ℕ) := Fin a × Axis q h × Axis q h
abbrev Col (a q h k : ℕ) := Point q a k × (Fin a ⊕ (Axis q h ⊕ Axis q h))
abbrev LA (h : ℕ) := Fin 2 ⊕ Fin h
abbrev CR (a h : ℕ) := Fin a × Fin h × Fin h
abbrev BR (a h : ℕ) := Fin a × ((Fin 2 × LA h) ⊕ (Fin h × Fin 2))
abbrev LR (a h : ℕ) := Fin a × LA h × LA h
abbrev XR (a : ℕ) := Fin a × Fin 2 × Fin 2
abbrev CE (a h k : ℕ) := Fin k × (Fin a ⊕ (Fin h ⊕ Fin h))
abbrev LE (a h k : ℕ) :=
  (Fin a × (Fin a ⊕ (LA h ⊕ LA h))) ⊕ (Fin k × (Fin 2 ⊕ Fin 2))
abbrev XE (a : ℕ) := Fin a × (Fin 2 ⊕ Fin 2)

def nc (a h : ℕ) := a*(h*h)
def nb (a h : ℕ) := a*(2*(2+h)+h*2)
def nl (a h k : ℕ) := a*(a+((2+h)+(2+h)))+k*(2+2)
def ns (a h k : ℕ) := k*(a+(h+h))
def nx (a : ℕ) := a*(2*2)

variable {a q h k : ℕ}

def crCode : CR a h ≃ Fin (nc a h) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def laCode : LA h ≃ Fin (2+h) := finSumFinEquiv

def brCode : BR a h ≃ Fin (nb a h) :=
  ((Equiv.refl (Fin a)).prodCongr
    (((((Equiv.refl (Fin 2)).prodCongr laCode).trans finProdFinEquiv).sumCongr
      (finProdFinEquiv : Fin h × Fin 2 ≃ Fin (h*2))).trans finSumFinEquiv)).trans
    finProdFinEquiv

def xrCode : XR a ≃ Fin (nx a) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def ceCode : CE a h k ≃ Fin (ns a h k) :=
  ((Equiv.refl (Fin k)).prodCongr
    (((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
    finProdFinEquiv

def leCode : LE a h k ≃ Fin (nl a h k) :=
  (((((Equiv.refl (Fin a)).prodCongr
    (((Equiv.refl (Fin a)).sumCongr ((laCode.sumCongr laCode).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finProdFinEquiv).sumCongr
    (((Equiv.refl (Fin k)).prodCongr finSumFinEquiv).trans finProdFinEquiv))).trans finSumFinEquiv

def xeCode : XE a ≃ Fin (nx a) :=
  ((Equiv.refl (Fin a)).prodCongr finSumFinEquiv).trans finProdFinEquiv

def localPartition : BR a h ⊕ CR a h ≃ LR a h where
  toFun := fun p => match p with
    | .inl (i,.inl (j,l)) => (i,.inl j,l)
    | .inl (i,.inr (j,l)) => (i,.inr j,.inl l)
    | .inr (i,j,l) => (i,.inr j,.inr l)
  invFun := fun p => match p with
    | (i,.inl j,l) => .inl (i,.inl (j,l))
    | (i,.inr j,.inl l) => .inl (i,.inr (j,l))
    | (i,.inr j,.inr l) => .inr (i,j,l)
  left_inv := by rintro (⟨i,⟨j,l⟩|⟨j,l⟩⟩|⟨i,j,l⟩) <;> rfl
  right_inv := by rintro ⟨i,j,l⟩; rcases j with j|j <;> rcases l with l|l <;> rfl

def localCode : Fin (nb a h+nc a h) ≃ LR a h :=
  (finSumFinEquiv.symm.trans (brCode.symm.sumCongr crCode.symm)).trans localPartition

def axisAt (b : Fin q) : LA h → Axis q h
  | .inl j => .inl (b,j)
  | .inr j => .inr j

theorem axisAt_injective (b : Fin q) : Function.Injective (axisAt (h:=h) b) := by
  intro u v H
  rcases u with u|u <;> rcases v with v|v <;> simp_all [axisAt]

def axisBlock : Axis q h → Option (Fin q)
  | .inl p => some p.1
  | .inr _ => none

def pointOwner : Point q a k → Option (Fin q)
  | .inl p => some p.1
  | .inr _ => none

def coreAt (j : Fin (nc a h)) : Row a q h :=
  let (i,u,v) := crCode.symm j
  (i,.inr u,.inr v)

def borderAt (b : Fin q) (j : Fin (nb a h)) : Row a q h :=
  let (i,u,v) := localPartition (.inl (brCode.symm j))
  (i,axisAt b u,axisAt b v)

def localAt (b : Fin q) (j : Fin (nb a h+nc a h)) : Row a q h :=
  let (i,u,v) := localCode j
  (i,axisAt b u,axisAt b v)

def crossAt (b c : Fin q) (j : Fin (nx a)) : Row a q h :=
  let (i,u,v) := xrCode.symm j
  (i,.inl (b,u),.inl (c,v))

theorem coreAt_inj : Function.Injective (coreAt (a:=a) (q:=q) (h:=h)) := by
  intro i j H
  apply crCode.symm.injective
  rcases hi : crCode.symm i with ⟨x,u,v⟩
  rcases hj : crCode.symm j with ⟨y,w,z⟩
  simp_all [coreAt,Prod.mk.injEq]

theorem localAt_inj (b : Fin q) : Function.Injective (localAt (a:=a) (h:=h) b) := by
  intro i j H
  apply localCode.injective
  rcases hi : localCode i with ⟨x,u,v⟩
  rcases hj : localCode j with ⟨y,w,z⟩
  simpa [localAt,hi,hj,Prod.mk.injEq,(axisAt_injective b).eq_iff] using H

theorem crossAt_inj (b c : Fin q) : Function.Injective (crossAt (a:=a) (h:=h) b c) := by
  intro i j H
  apply xrCode.symm.injective
  rcases hi : xrCode.symm i with ⟨x,u,v⟩
  rcases hj : xrCode.symm j with ⟨y,w,z⟩
  simpa [crossAt,hi,hj,Prod.mk.injEq] using H

theorem localAt_border (b : Fin q) (j : Fin (nb a h)) :
    localAt b (finSumFinEquiv (.inl j))=borderAt b j := by
  simp [localAt,localCode,borderAt]

theorem localAt_core (b : Fin q) (j : Fin (nc a h)) :
    localAt b (finSumFinEquiv (.inr j))=coreAt j := by
  simp [localAt,localCode,localPartition,coreAt,axisAt]

open HeadCoreSupport (inside covered crossRegion)

theorem axis_preimage (b : Fin q) (j : Axis q h)
    (H : inside axisBlock (some b) j) : ∃ u,axisAt b u=j := by
  rcases j with ⟨v,w⟩|v
  · have hv : v=b := by simpa [inside,axisBlock] using H
    subst v
    exact ⟨.inl w,rfl⟩
  · exact ⟨.inr v,rfl⟩

theorem core_range (j : Row a q h) (H : inside axisBlock none j.2.1 ∧
    inside axisBlock none j.2.2) : j ∈ Set.range coreAt := by
  rcases j with ⟨i,j,l⟩
  rcases j with j|j <;> rcases l with l|l
  · simp [inside,axisBlock] at H
  · simp [inside,axisBlock] at H
  · simp [inside,axisBlock] at H
  · exact ⟨crCode (i,j,l),by simp [coreAt]⟩

theorem local_range (b : Fin q) (j : Row a q h)
    (H : inside axisBlock (some b) j.2.1 ∧ inside axisBlock (some b) j.2.2) :
    j ∈ Set.range (localAt b) := by
  obtain ⟨u,hu⟩ := axis_preimage b j.2.1 H.1
  obtain ⟨v,hv⟩ := axis_preimage b j.2.2 H.2
  exact ⟨localCode.symm (j.1,u,v),by simp [localAt,hu,hv]⟩

theorem cross_range (b c : Fin q) (j : Row a q h)
    (H : crossRegion axisBlock b c j.2.1 j.2.2) : j ∈ Set.range (crossAt b c) := by
  rcases j with ⟨i,j,l⟩
  rcases j with ⟨j,u⟩|j <;> rcases l with ⟨l,v⟩|l
  · have hh : j=b ∧ l=c := by simpa [crossRegion,axisBlock] using H
    obtain ⟨rfl,rfl⟩ := hh
    exact ⟨xrCode (i,u,v),by simp [crossAt]⟩
  · simp [crossRegion,axisBlock] at H
  · simp [crossRegion,axisBlock] at H
  · simp [crossRegion,axisBlock] at H

theorem local_inside (b : Fin q) (i : Fin (nb a h+nc a h)) :
    inside axisBlock (some b) (localAt b i).2.1 ∧
      inside axisBlock (some b) (localAt b i).2.2 := by
  rcases H : localCode i with ⟨x,j,l⟩
  rcases j with j|j <;> rcases l with l|l <;> simp [localAt,H,axisAt,inside,axisBlock]

theorem core_inside (i : Fin (nc a h)) : inside axisBlock none (coreAt (q:=q) i).2.1 ∧
    inside axisBlock none (coreAt (q:=q) i).2.2 := by
  rcases H : crCode.symm i with ⟨x,j,l⟩
  simp [coreAt,H,inside,axisBlock]

def read (D : Array ℤ) (width t i : ℕ) : ℤ := D[t*width+i]?.getD 0

def X (D : Data) : Point q a k → Fin a → ℤ
  | .inl (b,t), i => read D.pure (a+2*(h+2)) (b.val*a+t.val) i.val
  | .inr t, i => read D.marks (a+2*h) t.val i.val

def Y (D : Data) : Point q a k → Axis q h → ℤ
  | .inl (b,t),.inl (c,j) => if b=c then
      read D.pure (a+2*(h+2)) (b.val*a+t.val) (a+j.val) else 0
  | .inl (b,t),.inr j => read D.pure (a+2*(h+2)) (b.val*a+t.val) (a+2+j.val)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => read D.marks (a+2*h) t.val (a+j.val)

def Z (D : Data) : Point q a k → Axis q h → ℤ
  | .inl (b,t),.inl (c,j) => if b=c then
      read D.pure (a+2*(h+2)) (b.val*a+t.val) (a+h+2+j.val) else 0
  | .inl (b,t),.inr j => read D.pure (a+2*(h+2)) (b.val*a+t.val) (a+h+4+j.val)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => read D.marks (a+2*h) t.val (a+h+j.val)

def entry (D : Data) (j : Row a q h) (c : Col a q h k) : ℤ :=
  match c with
  | (t,.inl i) => if i=j.1 then Y D t j.2.1*Z D t j.2.2 else 0
  | (t,.inr (.inl u)) => if u=j.2.1 then X (h:=h) D t j.1*Z D t j.2.2 else 0
  | (t,.inr (.inr v)) => if v=j.2.2 then X (h:=h) D t j.1*Y D t j.2.1 else 0

def coreEq (u : CE a h k) : Col a q h k :=
  (Sum.inr u.1,match u.2 with
    | .inl i => .inl i
    | .inr (.inl j) => .inr (.inl (.inr j))
    | .inr (.inr j) => .inr (.inr (.inr j)))

def localEq (b : Fin q) : LE a h k → Col a q h k
  | .inl (t,.inl i) => (.inl (b,t),.inl i)
  | .inl (t,.inr (.inl j)) => (.inl (b,t),.inr (.inl (axisAt b j)))
  | .inl (t,.inr (.inr j)) => (.inl (b,t),.inr (.inr (axisAt b j)))
  | .inr (t,.inl j) => (.inr t,.inr (.inl (.inl (b,j))))
  | .inr (t,.inr j) => (.inr t,.inr (.inr (.inl (b,j))))

def crossEq (b c : Fin q) : XE a → Col a q h k
  | (t,.inl j) => (.inl (b,t),.inr (.inr (.inl (c,j))))
  | (t,.inr j) => (.inl (c,t),.inr (.inl (.inl (b,j))))

def coreMatrix (D : Data) : Matrix (Fin (ns a h k)) (Fin (nc a h)) ℤ :=
  fun u j => entry (q:=q) D (coreAt j) (coreEq (ceCode.symm u))

def localMatrix (D : Data) (b : Fin q) :
    Matrix (Fin (nl a h k)) (Fin (nb a h+nc a h)) ℤ :=
  fun u j => entry D (localAt b j) (localEq b (leCode.symm u))

def crossMatrix (D : Data) (b c : Fin q) : Matrix (Fin (nx a)) (Fin (nx a)) ℤ :=
  fun u j => entry (h:=h) (k:=k) D (crossAt b c j) (crossEq b c (xeCode.symm u))

def Xc (D : Data) (t : Point q a k) (i : Fin a) : ℂ := X (h:=h) D t i
def Yc (D : Data) (t : Point q a k) (j : Axis q h) : ℂ := Y D t j
def Zc (D : Data) (t : Point q a k) (j : Axis q h) : ℂ := Z D t j

theorem entry_eq (D : Data) (j : Row a q h) (c : Col a q h k) :
    tangent (Xc (h:=h) D) (Yc D) (Zc D) j c=(entry D j c:ℂ) := by
  rcases c with ⟨t,i|u|v⟩
  · by_cases H : i=j.1 <;> simp [tangent,entry,H,Yc,Zc,Int.cast_mul]
  · by_cases H : u=j.2.1 <;> simp [tangent,entry,H,Xc,Zc,Int.cast_mul]
  · by_cases H : v=j.2.2 <;> simp [tangent,entry,H,Xc,Yc,Int.cast_mul]

theorem supportedY (D : Data) : HeadCoreSupport.Supported axisBlock pointOwner (Yc (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Yc,Y,eq_comm]

theorem supportedZ (D : Data) : HeadCoreSupport.Supported axisBlock pointOwner (Zc (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Zc,Z,eq_comm]

theorem col_zero (D : Data) (f : Row a q h → ℂ) (t : Point q a k)
    (arm : Fin a ⊕ (Axis q h ⊕ Axis q h))
    (H : (∀ u,eval3 f u (Yc D t) (Zc D t)=0) ∧
      (∀ v,eval3 f (Xc (h:=h) D t) v (Zc D t)=0) ∧
      (∀ w,eval3 f (Xc (h:=h) D t) (Yc D t) w=0)) :
    ∑ j : Row a q h,(entry D j (t,arm):ℂ)*f j=0 := by
  classical
  rcases arm with i|u|v
  · have hh := H.1 (fun j => if i=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*(if i=j.1 then 1 else 0)*Yc D t j.2.1*Zc D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : i=j.1 <;> simp [entry,he,Yc,Zc,Int.cast_mul]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.1 (fun j => if u=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*Xc (h:=h) D t j.1*(if u=j.2.1 then 1 else 0)*Zc D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : u=j.2.1 <;> simp [entry,he,Xc,Zc,Int.cast_mul]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.2 (fun j => if v=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*Xc (h:=h) D t j.1*Yc D t j.2.1*(if v=j.2.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : v=j.2.2 <;> simp [entry,he,Xc,Yc,Int.cast_mul]
        all_goals ring
      _ = 0 := hh

theorem restrict_column {U : Type} [Fintype U] (D : Data) (e : U → Row a q h)
    (he : Function.Injective e) (c : Col a q h k) (f : Row a q h → ℂ)
    (H : ∑ j,(entry D j c:ℂ)*f j=0)
    (hs : ∀ j,j ∉ Set.range e → f j=0) : ∑ i,(entry D (e i) c:ℂ)*f (e i)=0 := by
  classical
  let M : Matrix (Col a q h k) (Row a q h) ℂ := fun c j => entry D j c
  exact HeadCoreFiniteKernel.restricted_row_zero M e he c f H
    (fun j hj => by rw [hs j hj,mul_zero])

open HeadCoreSupport (LocalTest CrossTest)

theorem local_from_tests (D : Data) (f : Row a q h → ℂ)
    (H : ∀ b : Option (Fin q),LocalTest axisBlock pointOwner
      (Xc (h:=h) (k:=k) D) (Yc D) (Zc D) b
      (HeadCoreSupport.cut (fun j l => inside axisBlock b j ∧ inside axisBlock b l) f)) :
    ((coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D).map (Int.castRingHom ℂ)).mulVec
      (fun j => f (coreAt j))=0 ∧
    ∀ b : Fin q,((localMatrix (a:=a) (h:=h) (k:=k) D b).map (Int.castRingHom ℂ)).mulVec
      (HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)))=0 := by
  classical
  constructor
  · funext u
    let g := HeadCoreSupport.cut (fun j l => inside axisBlock none j ∧ inside axisBlock none l) f
    let c := coreEq (q:=q) (ceCode.symm u)
    have ht : pointOwner c.1=none := rfl
    have H0 := col_zero D g c.1 c.2 (H none c.1 (Or.inl ht))
    have Hr := restrict_column D coreAt coreAt_inj c g H0 (by
      intro j hj
      have hn : ¬(inside axisBlock none j.2.1 ∧ inside axisBlock none j.2.2) :=
        fun e => hj (core_range j e)
      simp [g,HeadCoreSupport.cut,hn])
    have he (j : Fin (nc a h)) : g (coreAt j)=f (coreAt j) := by
      simp [g,HeadCoreSupport.cut,core_inside j]
    change (∑ j : Fin (nc a h), (entry D (coreAt j) c : ℂ)*f (coreAt j))=0
    simpa only [he] using Hr
  · intro b
    funext u
    let g := HeadCoreSupport.cut (fun j l => inside axisBlock (some b) j ∧ inside axisBlock (some b) l) f
    let c := localEq b (leCode.symm u)
    have ht : pointOwner c.1=some b ∨ pointOwner c.1=none := by
      rcases hu : leCode.symm u with ⟨t,i|j|l⟩|⟨t,j|l⟩ <;>
        simp [c,hu,localEq,pointOwner]
    have H0 := col_zero D g c.1 c.2 (H (some b) c.1 ht)
    have Hr := restrict_column D (localAt b) (localAt_inj b) c g H0 (by
      intro j hj
      have hn : ¬(inside axisBlock (some b) j.2.1 ∧ inside axisBlock (some b) j.2.2) :=
        fun e => hj (local_range b j e)
      simp [g,HeadCoreSupport.cut,hn])
    have he (j : Fin (nb a h+nc a h)) : g (localAt b j)=
        HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)) j := by
      have Hinside := local_inside b j
      have hg : g (localAt b j)=f (localAt b j) := by simp [g,HeadCoreSupport.cut,Hinside]
      rw [hg]
      obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin (nb a h) ⊕ Fin (nc a h) ≃ Fin (nb a h+nc a h)).surjective j
      rcases u with u|u
      · rw [localAt_border]
        simp [HeadCoreJointLift.localVec]
      · rw [localAt_core]
        simp [HeadCoreJointLift.localVec]
    change (∑ j : Fin (nb a h+nc a h), (entry D (localAt b j) c : ℂ)*
      HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)) j)=0
    simpa only [he] using Hr

theorem cross_from_test (D : Data) (b c : Fin q) (f : Row a q h → ℂ)
    (H : CrossTest pointOwner (Xc (h:=h) (k:=k) D) (Yc D) (Zc D) b c f)
    (hs : ∀ j,¬ crossRegion axisBlock b c j.2.1 j.2.2 → f j=0) :
    ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ)).mulVec
      (fun j => f (crossAt b c j))=0 := by
  classical
  funext u
  let d : Col a q h k := crossEq b c (xeCode.symm u)
  have h0 : ∑ j : Row a q h,(entry D j d:ℂ)*f j=0 := by
    rcases hu : xeCode.symm u with ⟨t,j|j⟩
    · have hh := H.2 (.inl (b,t)) rfl (fun l => if (.inl (c,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*Xc (h:=h) D (.inl (b,t)) p.1*Yc D (.inl (b,t)) p.2.1*
            (if (.inl (c,j):Axis q h)=p.2.2 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (c,j):Axis q h)=p.2.2 <;>
            simp [d,hu,crossEq,entry,e,Xc,Yc,Int.cast_mul]
          all_goals ring
        _ = 0 := hh
    · have hh := H.1 (.inl (c,t)) rfl (fun l => if (.inl (b,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*Xc (h:=h) D (.inl (c,t)) p.1*
            (if (.inl (b,j):Axis q h)=p.2.1 then 1 else 0)*Zc D (.inl (c,t)) p.2.2 := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (b,j):Axis q h)=p.2.1 <;>
            simp [d,hu,crossEq,entry,e,Xc,Zc,Int.cast_mul]
          all_goals ring
        _ = 0 := hh
  have Hr := restrict_column D (crossAt b c) (crossAt_inj b c) d f h0
    (fun j hj => hs j (fun e => hj (cross_range b c j e)))
  change (∑ j : Fin (nx a), (entry D (crossAt b c j) d : ℂ)*f (crossAt b c j))=0
  exact Hr

theorem spans (D : Data) (hb : nb a h≤nl a h k)
    (hstack : 0<ns a h k+q*(nl a h k-nb a h))
    (Hloc : ∀ b : Fin q,HeadCorePackedCheck.localOK
      (localMatrix (a:=a) (h:=h) (k:=k) D b) hb=true)
    (Hstack : HeadCorePackedCheck.stackOK (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D)
      (localMatrix D) hb hstack=true)
    (Hcross : ∀ b c : Fin q,b≠c → HeadCorePackedCheck.crossOK
      (crossMatrix (a:=a) (h:=h) (k:=k) D b c)=true) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  apply HeadCoreSupport.spans axisBlock pointOwner (Xc (h:=h) D) (Yc D) (Zc D)
    (supportedY D) (supportedZ D)
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := HeadCoreJointLift.complex_local_zero
      (coreMatrix (q:=q) D) (localMatrix D)
      (HeadCorePackedCheck.local_zero_checked _ _ hb hstack Hloc Hstack)
      (fun j => f (coreAt j)) (fun b j => f (borderAt b j)) hc hl
    rcases j with ⟨i,u,v⟩
    rcases u with ⟨b,u⟩|u <;> rcases v with ⟨c,v⟩|v
    · have he : b=c := by simpa [HeadCoreSupport.covered,axisBlock] using hj
      subst c
      have hh := congrFun (hz b) (brCode (i,.inl (u,.inl v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz b) (brCode (i,.inl (u,.inr v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz c) (brCode (i,.inr (u,v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun hv (crCode (i,u,v))
      simpa [coreAt] using hh
  · intro b c hbc f hsupport H
    have h0 := HeadCorePackedCheck.cross_zero _ (Hcross b c hbc) _
      (cross_from_test D b c f H hsupport)
    funext j
    by_cases hj : crossRegion axisBlock b c j.2.1 j.2.2
    · obtain ⟨i,rfl⟩ := cross_range b c j hj
      exact congrFun h0 i
    · exact hsupport j hj

theorem bounded (a m q h k : ℕ) (D : Data) (hm : m=q*2+h)
    (hr : SquareWidthAnchors.expected a m=q*a+k)
    (hb : nb a h≤nl a h k) (hs : 0<ns a h k+q*(nl a h k-nb a h))
    (Hloc : ∀ b : Fin q,HeadCorePackedCheck.localOK
      (localMatrix (a:=a) (h:=h) (k:=k) D b) hb=true)
    (Hstack : HeadCorePackedCheck.stackOK (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D)
      (localMatrix D) hb hs=true)
    (Hcross : ∀ b c : Fin q,b≠c → HeadCorePackedCheck.crossOK
      (crossMatrix (a:=a) (h:=h) (k:=k) D b c)=true) :
    SquareWidthAnchors.BoundedSquare a m := by
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q a k ≃ Fin (SquareWidthAnchors.expected a m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  exact GenericSquareGrowth.bounded_of_spans a m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm
      (spans D hb hs Hloc Hstack Hcross))

#print axioms spans
#print axioms bounded

end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
