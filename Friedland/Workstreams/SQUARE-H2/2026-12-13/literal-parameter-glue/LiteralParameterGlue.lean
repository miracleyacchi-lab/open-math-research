import ResearchVerification.Friedland.SquareH2.HeadCoreJointLift
import ResearchVerification.Friedland.SquareH2.HeadCoreSupport
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCrossKernel
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionFieldPolynomialTransfer

/-! Literal common-core polynomial parameter family.
The same actual supported factors occur in the core, local and cross
matrices. The original coordinate restrictions are copied verbatim
from HeadCoreFactorPort (apart from coefficient polymorphism).
No packed finite certificate library is imported.
-/
namespace ResearchVerification.Friedland.SquareH2.LiteralParameterGlue

open Matrix GroupedCollisionGlue MvPolynomial
open scoped BigOperators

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



structure Data (R : Type) (a q h k : ℕ) where
  x : Point q a k → Fin a → R
  y : Point q a k → LA h → R
  z : Point q a k → LA h → R

section Ring
variable {R : Type} [CommRing R]

def X (D : Data R a q h k) : Point q a k → Fin a → R := D.x

def Y (D : Data R a q h k) : Point q a k → Axis q h → R
  | .inl (b,t),.inl (c,j) => if b=c then D.y (.inl (b,t)) (.inl j) else 0
  | .inl (b,t),.inr j => D.y (.inl (b,t)) (.inr j)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => D.y (.inr t) (.inr j)

def Z (D : Data R a q h k) : Point q a k → Axis q h → R
  | .inl (b,t),.inl (c,j) => if b=c then D.z (.inl (b,t)) (.inl j) else 0
  | .inl (b,t),.inr j => D.z (.inl (b,t)) (.inr j)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => D.z (.inr t) (.inr j)

def entry (D : Data R a q h k) (j : Row a q h) (c : Col a q h k) : R :=
  match c with
  | (t,.inl i) => if i=j.1 then Y D t j.2.1*Z D t j.2.2 else 0
  | (t,.inr (.inl u)) => if u=j.2.1 then X D t j.1*Z D t j.2.2 else 0
  | (t,.inr (.inr v)) => if v=j.2.2 then X D t j.1*Y D t j.2.1 else 0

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

def coreMatrix (D : Data R a q h k) : Matrix (Fin (ns a h k)) (Fin (nc a h)) R :=
  fun u j => entry (q:=q) D (coreAt j) (coreEq (ceCode.symm u))

def localMatrix (D : Data R a q h k) (b : Fin q) :
    Matrix (Fin (nl a h k)) (Fin (nb a h+nc a h)) R :=
  fun u j => entry D (localAt b j) (localEq b (leCode.symm u))

def crossMatrix (D : Data R a q h k) (b c : Fin q) : Matrix (Fin (nx a)) (Fin (nx a)) R :=
  fun u j => entry (h:=h) (k:=k) D (crossAt b c j) (crossEq b c (xeCode.symm u))



def jointMatrix (D : Data R a q h k) :=
  HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)

def mapData {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : Data S a q h k :=
  ⟨fun t i => f (D.x t i),fun t i => f (D.y t i),fun t i => f (D.z t i)⟩

theorem mapY {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (t : Point q a k) (j : Axis q h) :
    Y (mapData f D) t j=f (Y D t j) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Y,mapData,H]
  · rfl
  · simp [Y]
  · rfl

theorem mapZ {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (t : Point q a k) (j : Axis q h) :
    Z (mapData f D) t j=f (Z D t j) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Z,mapData,H]
  · rfl
  · simp [Z]
  · rfl

theorem mapEntry {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (j : Row a q h) (u : Col a q h k) :
    entry (mapData f D) j u=f (entry D j u) := by
  rcases u with ⟨t,i|i|i⟩
  · by_cases H : i=j.1
    · simp only [entry,if_pos H,map_mul,mapY,mapZ]
    · simp [entry,H]
  · by_cases H : i=j.2.1
    · rw [show entry (mapData f D) j (t,.inr (.inl i)) =
          X (mapData f D) t j.1 * Z (mapData f D) t j.2.2 by simp only [entry,if_pos H],
        mapZ]
      simp only [entry,if_pos H,map_mul,X,mapData]
    · simp [entry,H]
  · by_cases H : i=j.2.2
    · rw [show entry (mapData f D) j (t,.inr (.inr i)) =
          X (mapData f D) t j.1 * Y (mapData f D) t j.2.1 by simp only [entry,if_pos H],
        mapY]
      simp only [entry,if_pos H,map_mul,X,mapData]
    · simp [entry,H]

theorem mapCore {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : (coreMatrix D).map f=coreMatrix (mapData f D) := by
  ext i j
  exact (mapEntry f D _ _).symm

theorem mapLocal {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (b : Fin q) :
    (localMatrix D b).map f=localMatrix (mapData f D) b := by
  ext i j
  exact (mapEntry f D _ _).symm

theorem mapCross {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (b c : Fin q) :
    (crossMatrix D b c).map f=crossMatrix (mapData f D) b c := by
  ext i j
  exact (mapEntry f D _ _).symm

theorem mapJoint {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : (jointMatrix D).map f=jointMatrix (mapData f D) := by
  unfold jointMatrix
  rw [HeadCoreJointLift.joint_map,mapCore]
  congr 1
  funext b
  exact mapLocal f D b

end Ring

section Field
variable {K : Type} [Field K]

theorem supportedY (D : Data K a q h k) : HeadCoreSupport.Supported axisBlock pointOwner (Y (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Y,Y,eq_comm]

theorem supportedZ (D : Data K a q h k) : HeadCoreSupport.Supported axisBlock pointOwner (Z (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Z,Z,eq_comm]

theorem col_zero (D : Data K a q h k) (f : Row a q h → K) (t : Point q a k)
    (arm : Fin a ⊕ (Axis q h ⊕ Axis q h))
    (H : (∀ u,eval3 f u (Y D t) (Z D t)=0) ∧
      (∀ v,eval3 f (X (h:=h) D t) v (Z D t)=0) ∧
      (∀ w,eval3 f (X (h:=h) D t) (Y D t) w=0)) :
    ∑ j : Row a q h,(entry D j (t,arm):K)*f j=0 := by
  classical
  rcases arm with i|u|v
  · have hh := H.1 (fun j => if i=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*(if i=j.1 then 1 else 0)*Y D t j.2.1*Z D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : i=j.1 <;> simp [entry,he,Y,Z]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.1 (fun j => if u=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*X (h:=h) D t j.1*(if u=j.2.1 then 1 else 0)*Z D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : u=j.2.1 <;> simp [entry,he,X,Z]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.2 (fun j => if v=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*X (h:=h) D t j.1*Y D t j.2.1*(if v=j.2.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : v=j.2.2 <;> simp [entry,he,X,Y]
        all_goals ring
      _ = 0 := hh

theorem restrict_column {U : Type} [Fintype U] (D : Data K a q h k) (e : U → Row a q h)
    (he : Function.Injective e) (c : Col a q h k) (f : Row a q h → K)
    (H : ∑ j,(entry D j c:K)*f j=0)
    (hs : ∀ j,j ∉ Set.range e → f j=0) : ∑ i,(entry D (e i) c:K)*f (e i)=0 := by
  classical
  let M : Matrix (Col a q h k) (Row a q h) K := fun c j => entry D j c
  exact HeadCoreFiniteKernel.restricted_row_zero M e he c f H
    (fun j hj => by rw [hs j hj,mul_zero])

open HeadCoreSupport (LocalTest CrossTest)

theorem local_from_tests (D : Data K a q h k) (f : Row a q h → K)
    (H : ∀ b : Option (Fin q),LocalTest axisBlock pointOwner
      (X (h:=h) (k:=k) D) (Y D) (Z D) b
      (HeadCoreSupport.cut (fun j l => inside axisBlock b j ∧ inside axisBlock b l) f)) :
    (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D).mulVec
      (fun j => f (coreAt j))=0 ∧
    ∀ b : Fin q,(localMatrix (a:=a) (h:=h) (k:=k) D b).mulVec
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
    change (∑ j : Fin (nc a h), (entry D (coreAt j) c : K)*f (coreAt j))=0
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
    change (∑ j : Fin (nb a h+nc a h), (entry D (localAt b j) c : K)*
      HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)) j)=0
    simpa only [he] using Hr

theorem cross_from_test (D : Data K a q h k) (b c : Fin q) (f : Row a q h → K)
    (H : CrossTest pointOwner (X (h:=h) (k:=k) D) (Y D) (Z D) b c f)
    (hs : ∀ j,¬ crossRegion axisBlock b c j.2.1 j.2.2 → f j=0) :
    (crossMatrix (a:=a) (h:=h) (k:=k) D b c).mulVec
      (fun j => f (crossAt b c j))=0 := by
  classical
  funext u
  let d : Col a q h k := crossEq b c (xeCode.symm u)
  have h0 : ∑ j : Row a q h,(entry D j d:K)*f j=0 := by
    rcases hu : xeCode.symm u with ⟨t,j|j⟩
    · have hh := H.2 (.inl (b,t)) rfl (fun l => if (.inl (c,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*X (h:=h) D (.inl (b,t)) p.1*Y D (.inl (b,t)) p.2.1*
            (if (.inl (c,j):Axis q h)=p.2.2 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (c,j):Axis q h)=p.2.2 <;>
            simp [d,hu,crossEq,entry,e,X,Y]
          all_goals ring
        _ = 0 := hh
    · have hh := H.1 (.inl (c,t)) rfl (fun l => if (.inl (b,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*X (h:=h) D (.inl (c,t)) p.1*
            (if (.inl (b,j):Axis q h)=p.2.1 then 1 else 0)*Z D (.inl (c,t)) p.2.2 := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (b,j):Axis q h)=p.2.1 <;>
            simp [d,hu,crossEq,entry,e,X,Z]
          all_goals ring
        _ = 0 := hh
  have Hr := restrict_column D (crossAt b c) (crossAt_inj b c) d f h0
    (fun j hj => hs j (fun e => hj (cross_range b c j e)))
  change (∑ j : Fin (nx a), (entry D (crossAt b c j) d : K)*f (crossAt b c j))=0
  exact Hr



theorem joint_zero (D : Data K a q h k)
    (H : Function.Injective (jointMatrix D).mulVec)
    (v : Fin (nc a h) → K) (z : Fin q → Fin (nb a h) → K)
    (hc : (coreMatrix D).mulVec v=0)
    (hl : ∀ b,(localMatrix D b).mulVec (HeadCoreJointLift.localVec v (z b))=0) :
    v=0 ∧ ∀ b,z b=0 := by
  let f : Fin (nc a h) ⊕ (Fin q × Fin (nb a h)) → K :=
    Sum.elim v (fun p => z p.1 p.2)
  have hf : (jointMatrix D).mulVec f=0 := by
    funext i
    rcases i with i|⟨b,u⟩
    · change (HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)).mulVec f (.inl i)=0
      rw [HeadCoreJointLift.core_apply]
      exact congrFun hc i
    · change (HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)).mulVec f (.inr (b,u))=0
      rw [HeadCoreJointLift.local_apply]
      exact congrFun (hl b) u
  have hz : f=0 := H (hf.trans (Matrix.mulVec_zero _).symm)
  exact ⟨by funext j; exact congrFun hz (.inl j),
    fun b => by funext j; exact congrFun hz (.inr (b,j))⟩

end Field

section Complex

theorem spans (D : Data ℂ a q h k)
    (Hloc : Function.Injective (jointMatrix D).mulVec)
    (Hcross : ∀ b c : Fin q,b≠c → Function.Injective (crossMatrix D b c).mulVec) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  apply HeadCoreSupport.spans axisBlock pointOwner (X D) (Y D) (Z D)
    (supportedY D) (supportedZ D)
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := joint_zero D Hloc (fun j => f (coreAt j))
      (fun b j => f (borderAt b j)) hc hl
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
    have hz := cross_from_test D b c f H hsupport
    have h0 : (fun j => f (crossAt b c j))=0 :=
      Hcross b c hbc (hz.trans (Matrix.mulVec_zero _).symm)
    funext j
    by_cases hj : crossRegion axisBlock b c j.2.1 j.2.2
    · obtain ⟨i,rfl⟩ := cross_range b c j hj
      exact congrFun h0 i
    · exact hsupport j hj



abbrev Param (a q h k : ℕ) := Point q a k × (Fin a ⊕ (LA h ⊕ LA h))

def ofParams {R : Type} (v : Param a q h k → R) : Data R a q h k :=
  ⟨fun t i => v (t,.inl i),fun t j => v (t,.inr (.inl j)),
    fun t j => v (t,.inr (.inr j))⟩

def toParams {R : Type} (D : Data R a q h k) : Param a q h k → R
  | (t,.inl i) => D.x t i
  | (t,.inr (.inl j)) => D.y t j
  | (t,.inr (.inr j)) => D.z t j

theorem of_to {R : Type} (D : Data R a q h k) : ofParams (toParams D)=D := by
  cases D
  rfl

noncomputable def symbolic : Data (MvPolynomial (Param a q h k) ℂ) a q h k :=
  ofParams MvPolynomial.X

theorem eval_symbolic (v : Param a q h k → ℂ) :
    mapData (eval v) symbolic=ofParams v := by
  unfold symbolic ofParams mapData
  simp

/-- The exact cyclic witness on one pair of distinct heads, with
all other parameters arbitrary (here set to zero). -/
def crossData (b c : Fin q) (σ : Fin a ≃ Fin a) (s : Fin a → ℂ) :
    Data ℂ a q h k where
  x := fun t i => match t with
    | .inl (g,t) =>
      if g=b then (if i=t then 1 else 0)
      else if g=c then (if i=t then 1 else 0)+(if i=σ t then 1 else 0) else 0
    | .inr _ => 0
  y := fun t j => match t,j with
    | .inl (g,t),.inl j => if g=b then if j=0 then 1 else s t else 0
    | _,_ => 0
  z := fun t j => match t,j with
    | .inl (g,t),.inl j => if g=c then if j=0 then 1 else s t else 0
    | _,_ => 0

theorem cross_row (D : Data ℂ a q h k) (b c : Fin q) (v : Fin (nx a) → ℂ)
    (u : XE a) (hv : (crossMatrix D b c).mulVec v=0) :
    (∑ j : XR a,entry D (j.1,.inl (b,j.2.1),.inl (c,j.2.2)) (crossEq b c u)*
      v (xrCode j))=0 := by
  have H := congrFun hv (xeCode u)
  change (∑ j : Fin (nx a),entry D (crossAt b c j)
    (crossEq b c (xeCode.symm (xeCode u)))*v j)=0 at H
  rw [Equiv.symm_apply_apply] at H
  rw [← xrCode.sum_comp (fun j => entry D (crossAt b c j) (crossEq b c u)*v j)] at H
  simpa [crossAt] using H

theorem cross_witness (b c : Fin q) (hbc : b≠c)
    (σ : Fin a ≃ Fin a) (s : Fin a → ℂ) (hs : ∀ i,s i≠s (σ i)) :
    ∃ D : Data ℂ a q h k,Function.Injective (crossMatrix D b c).mulVec := by
  classical
  let D : Data ℂ a q h k := crossData b c σ s
  refine ⟨D,?_⟩
  have hz (v : Fin (nx a) → ℂ) (hv : (crossMatrix D b c).mulVec v=0) : v=0 := by
    let F : Fin a → Fin 2 → Fin 2 → ℂ := fun i j l => v (xrCode (i,j,l))
    have hY (i : Fin a) (j : Fin 2) : F i 0 j+s i*F i 1 j=0 := by
      have H := cross_row D b c v (i,.inl j) hv
      simp [D,crossData,entry,crossEq,X,Y,Fintype.sum_prod_type,
        Fin.sum_univ_two,ite_mul,mul_ite] at H
      rw [Finset.sum_add_distrib] at H
      simpa [F,Finset.sum_ite_eq,Finset.sum_ite_eq'] using H
    have hZ (i : Fin a) (j : Fin 2) : F i j 0+s i*F i j 1+
        (F (σ i) j 0+s i*F (σ i) j 1)=0 := by
      have H := cross_row D b c v (i,.inr j) hv
      have H' : (∑ x : Fin a, ((if x=i then (1:ℂ) else 0)+
          (if x=σ i then 1 else 0))*(F x j 0+s i*F x j 1))=0 := by
        simp [D,crossData,entry,crossEq,X,Z,Ne.symm hbc,
          Fintype.sum_prod_type,Fin.sum_univ_two,ite_mul,mul_ite] at H
        convert H using 1
        apply Finset.sum_congr rfl
        intro x _
        dsimp [F]
        ring
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true] at H'
      exact H'
    have hF := UniversalTwoHeadCross.cross_kernel_zero σ s hs F hY hZ
    funext j
    obtain ⟨⟨i,u,w⟩,rfl⟩ := xrCode.surjective j
    exact congrFun (congrFun (congrFun hF i) u) w
  intro v w he
  apply sub_eq_zero.mp
  apply hz
  rw [Matrix.mulVec_sub,he,sub_self]

/-- A covered witness and independent witnesses for the ordered
cross sectors can be specialized simultaneously. Neither the
covered witness nor the cross witnesses need agree beforehand. -/
theorem common (D : Data ℂ a q h k)
    (hl : Function.Injective (jointMatrix D).mulVec)
    (hc : ∀ b c : Fin q,b≠c → ∃ E : Data ℂ a q h k,
      Function.Injective (crossMatrix E b c).mulVec) :
    ∃ E : Data ℂ a q h k,Function.Injective (jointMatrix E).mulVec ∧
      ∀ b c : Fin q,b≠c → Function.Injective (crossMatrix E b c).mulVec := by
  classical
  let P := Param a q h k
  let J := jointMatrix (symbolic (a:=a) (q:=q) (h:=h) (k:=k))
  have hJ : Function.Injective (J.map (eval (toParams D))).mulVec := by
    dsimp [J]
    rw [mapJoint,eval_symbolic,of_to]
    exact hl
  obtain ⟨A,hA,hAgood⟩ := FieldPolynomialTransfer.injectivity_polynomial J _ hJ
  let I := {p : Fin q × Fin q // p.1≠p.2}
  let M (p : I) := crossMatrix (symbolic (a:=a) (q:=q) (h:=h) (k:=k)) p.val.1 p.val.2
  have hw (p : I) : ∃ v : P → ℂ,Function.Injective ((M p).map (eval v)).mulVec := by
    obtain ⟨E,hE⟩ := hc p.val.1 p.val.2 p.property
    refine ⟨toParams E,?_⟩
    dsimp [M]
    rw [mapCross,eval_symbolic,of_to]
    exact hE
  choose v hv using hw
  choose Q hQ hgood using fun p => FieldPolynomialTransfer.injectivity_polynomial (M p) (v p) (hv p)
  have hp : (∏ p : I,Q p)≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => hQ p)
  have hprod : A*(∏ p : I,Q p)≠0 := mul_ne_zero hA hp
  have hex : ∃ w : P → ℂ,eval w (A*(∏ p : I,Q p))≠0 := by
    by_contra! H
    apply hprod
    apply MvPolynomial.funext
    intro w
    rw [H w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul,map_prod] at hw
  obtain ⟨hAw,hQw⟩ := mul_ne_zero_iff.mp hw
  refine ⟨ofParams w,?_,?_⟩
  · have H := hAgood w hAw
    dsimp [J] at H
    rw [mapJoint,eval_symbolic] at H
    exact H
  · intro b c hbc
    let p : I := ⟨(b,c),hbc⟩
    have H := hgood p w (Finset.prod_ne_zero_iff.mp hQw p (Finset.mem_univ p))
    dsimp [M,p] at H
    rw [mapCross,eval_symbolic] at H
    exact H

theorem bounded_of_local (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℂ a q h k) (hl : Function.Injective (jointMatrix D).mulVec) :
    SquareWidthAnchors.BoundedSquare a m := by
  obtain ⟨n,rfl⟩ : ∃ n,a=n+2 := ⟨a-2,by omega⟩
  have hc (b c : Fin q) (hbc : b≠c) :
      ∃ E : Data ℂ (n+2) q h k,Function.Injective (crossMatrix E b c).mulVec := by
    apply cross_witness b c hbc (UniversalTwoHeadCross.cycle n) (fun i => (i.val:ℂ))
    intro i he
    apply UniversalTwoHeadCross.cycle_ne n i
    apply Fin.ext
    exact Nat.cast_injective he
  obtain ⟨E,hE,hcross⟩ := common D hl hc
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q (n+2) k ≃ Fin (SquareWidthAnchors.expected (n+2) m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  exact GenericSquareGrowth.bounded_of_spans _ m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm (spans E hE hcross))

/-- Only a modular covered kernel is required. No numerical
cross matrices, no common actual finite-field specialization. -/
theorem bounded_of_modular (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℤ a q h k)
    (hl : ∀ v, (jointMatrix (mapData (Int.castRingHom (ZMod 1009)) D)).mulVec v=0 → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_local a m q h k ha hm hr (mapData (Int.castRingHom ℂ) D)
  intro v w he
  have H : (jointMatrix (mapData (Int.castRingHom ℂ) D)).mulVec (v-w)=0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  rw [← mapJoint] at H
  apply sub_eq_zero.mp
  apply HeadCoreJointLift.complex_kernel (jointMatrix D) _ _ H
  intro x hx
  change ((jointMatrix D).map (Int.castRingHom (ZMod 1009))).mulVec x=0 at hx
  rw [mapJoint] at hx
  exact hl x hx

end Complex

#print axioms mapJoint
#print axioms joint_zero
#print axioms cross_witness
#print axioms common
#print axioms bounded_of_modular
end ResearchVerification.Friedland.SquareH2.LiteralParameterGlue
