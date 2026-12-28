import SharedGrid
namespace RectangularH3.Upper.Link
open CrossRange Backwards107
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

def highScope (P : Scope) : Scope := fun a b c =>
  unpaid P a b c ∧ 6*L a b<deficit a b c
def groupScope (P : Scope) : Scope := fun a b c =>
  unpaid P a b c ∧ commonFive a b c ∧ shared a b c ∧ ¬spent a b c
def parityScope (P : Scope) : Scope := fun a b c =>
  unpaid P a b c ∧ commonFive a b c ∧ oddDemand a b c
def remainingThree (P H : Scope) : Prop :=
  fourthAt (highScope P) H ∧ fourthAt (groupScope P) H ∧ fourthAt (parityScope P) H

theorem branches (P H : Scope) : fourthAt (unpaid P) H ↔ remainingThree P H := by
  constructor
  · intro g
    exact ⟨fun st p=>g st ⟨p.1.1,p.2⟩,fun st p=>g st ⟨p.1.1,p.2⟩,fun st p=>g st ⟨p.1.1,p.2⟩⟩
  rintro ⟨large,group,odd⟩ a b c st p
  have h:=p.1.2
  rcases h with w|⟨mid,z|z⟩
  · exact large st ⟨⟨p.1,w⟩,p.2⟩
  · exact group st ⟨⟨p.1,mid,z⟩,p.2⟩
  exact odd st ⟨⟨p.1,mid,z⟩,p.2⟩

theorem rejection (P H : Scope) :
    fourthAt (rejectedAll P) H ↔ remainingThree (rejectedAll P) H :=
  (allAfterReject P H).trans (branches _ _)

theorem knownSubdomain (P H : Scope) :
    fourthAt (fun a b c=>rejectedAll P a b c ∧
      (test62 a b c ∨ done a b c ∨ removed a b c ∨
       (commonFive a b c ∧ shared a b c ∧ spent a b c))) H := by
  intro a b c st p lo gap ha nh _
  rcases p.1.2 with z|z|z|⟨mid,sh,q⟩
  · exact (p.1.1.2 (knows ha st.ordered₁ (by omega) gap z)).elim
  · exact doneGrid ha st.ordered₁ gap z
  · exact (nh (gate ha st.ordered₁ (by omega) z)).elim
  exact reuse mid sh q

def outcome : Prop :=
  target ∧ (∀ P H : Scope, fourthAt P H ↔ remainingThree P H) ∧
    (∀ {a b c : ℕ}, Strict a b c → 48≤a → L a b<c → 3*b<deficit a b c →
       (deficit a b c≤5*L a b ∨ (62≤b ∧ deficit a b c≤6*L a b) ∨
        (deficit a b c/L a b+3)^2*L a b≤a*b) →
       GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ∧ GridSpan 48 48 480 1927

theorem joined (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) : outcome := by
  have steps:=combine u f g T r
  have endpt:=finish steps g
  refine ⟨endpt,fun P H=>((total endpt P H).trans (pay _ _)).trans (branches _ _),?_,steps.2.2.2.2⟩
  intro a b c st ha lo gap h
  apply endpt.1 st ha lo gap
  rcases h with z|z|z
  · exact .inl (.inl z)
  · exact .inr z
  exact .inl (.inr (.inr (.inl z)))

theorem highNecessary {P : Scope} (z : highScope P a b c) (ha : 48≤a) (ab : a≤b)
    (late : 3*L a b≤2*c) :
    let l:=L a b
    let e:=deficit a b c
    let s:=e/l
    let y:=e%l
    6≤s ∧ 0<y ∧ a*b<(s+3)^2*l ∧ s*(s-1)+2*min s y≤l+10 ∧ 8*s≤l ∧
      (c+l)^2<4*(a*b)*l ∧ c*(c+l)<a*b*l+11*l*(c+l) := by
  intro l e s y
  have ll : l+2=a+b:=by unfold l L;omega
  have small:=z.1.1.1.1
  have rm:=small.1.1
  have sub : left P a b c:=⟨rm.1,rm.2.1⟩
  obtain ⟨_,v,_,w,x,t,u⟩:=both sub ha ab late
  have strict : 6*l<e:=z.2
  have prod : a*b<(s+3)^2*l :=
    Nat.lt_of_not_ge (fun h=>small.2 (.inr (.inr (.inl h))))
  exact ⟨(Nat.le_div_iff_mul_le (by omega : 0<l)).2 strict.le,v,prod,w,x,t,u⟩
#print axioms branches
#print axioms rejection
#print axioms knownSubdomain
#print axioms joined
#print axioms highNecessary
#print outcome
end RectangularH3.Upper.Link
