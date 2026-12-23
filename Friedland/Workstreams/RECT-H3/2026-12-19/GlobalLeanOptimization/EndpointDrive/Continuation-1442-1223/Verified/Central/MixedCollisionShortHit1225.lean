import EarlyBalancedOwners100
import Plateau
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

/-- Pure natural-number ledger gate (finite cyclic labels) for the
actual mixed marked/starless short collision construction. No geometric
span, raw point, rank-open condition or choice of marks is a premise. -/
def mixedCollisionShortHit1225 (a b c : ℕ) : Prop :=
  ∃ ha : 7≤a,
    letI : NeZero a := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<7) ha)⟩
    ∃ (k : ℕ) (G : Equiv.Perm (Fin a)) (y δ σ : Fin a→ℕ),
    2≤k ∧ k+3≤a ∧ (2*k+2=a ∨ 2*k+1=a ∨ 2*k=a) ∧
    (∀u,G u=u+Fin.ofNat a k) ∧
    let R:=expected a b c
    let M:=balancedOwner100 a R
    let next:=finRotate a
    let prev:=next.symm
    let out:=G.trans next
    let d:=fun u=>M u+M (next u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let pc:=fun u=>M u-q u-eps u
    let ell:=fun g=>c-b-d (prev g)
    let K:=fun g=>b-M g
    let i:=fun g=>G.symm g
    let j:=fun g=>prev (i g)
    let p:=prev
    (∀u,2≤d u) ∧ (∀u,d u<b-M (G u)) ∧ (∀u,d u<b-M (out u)) ∧
    (∀u,b-M (G u)+3≤pc u) ∧ (∀u,0<rem u→2*d u-rem u≤pc u) ∧
    (∀g,M (prev g)+M g≤c) ∧
    (∀g,pc (i g)+eps (i g)+q (j g)+eps (j g)≤ell g) ∧
    (∀g,((pc (i g)+eps (i g))*(d (i g)+1)-rem (i g))+
      (q (j g)*(d (j g)+1)+eps (j g)*(r (j g)+1))+δ g=K g*ell g) ∧
    (∀g,0<rem (j g)→(a-4)*K g+pc (j g)≤δ g) ∧
    (∀g,0<rem (j g)→pc (j g)+(K g-min (K g) (pc (j g)-(d (j g)-r (j g))))*ell g≤δ g) ∧
    (∀g,rem (j g)=0→(a-3)*K g≤δ g) ∧
    (∀g,δ g=R-M g-M (p g)-pc (i g)-eps (i g)-q (j g)-eps (j g)-σ g)

#print axioms mixedCollisionShortHit1225
end RectangularH3.Backwards107
