import X2AllMarkedShortGrid0812
import Plateau
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

/-- Pure natural-number ledger gate (finite cyclic labels) for the
actual all-marked short noncollision construction. No geometric
span, raw point, rank-open condition or choice of marks is a premise. -/
def allMarkedShortHit0812 (a b c : ℕ) : Prop :=
  ∃ ha : 7≤a,
    letI : NeZero a := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<7) ha)⟩
    ∃ (k : ℕ) (G : Equiv.Perm (Fin a)) (y δ σ : Fin a→ℕ),
    2≤k ∧ k+3≤a ∧ 2*k+2≠a ∧ 2*k+1≠a ∧ 2*k≠a ∧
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
    (∀g,0<rem (i g)) ∧ (∀g,0<rem (j g)) ∧
    (∀g,pc (i g)+eps (i g)+q (j g)+eps (j g)≤ell g) ∧
    (∀g,((pc (i g)+eps (i g))*(d (i g)+1)-r (i g))+
      (q (j g)*(d (j g)+1)+eps (j g)*(r (j g)+1))+δ g=K g*ell g) ∧
    (∀g,(a-4)*K g+pc (j g)≤δ g) ∧
    (∀g,pc (j g)+(K g-min (K g) (pc (j g)-(d (j g)-r (j g))))*ell g≤δ g) ∧
    (∀g,δ g=R-M g-M (p g)-pc (i g)-eps (i g)-q (j g)-eps (j g)-σ g)

theorem grid_of_all_marked_short_hit0812 {a b c : ℕ} (h : allMarkedShortHit0812 a b c) :
    GridSpan a b c (expected a b c) := by
  unfold allMarkedShortHit0812 at h
  obtain ⟨ha,h⟩ := h
  let _ : NeZero a := ⟨by omega⟩
  obtain ⟨k,G,y,δ,σ,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
    hi,hj,hShort,h78,hX1a,hX1b,h75⟩ := h
  exact RectangularH3.X2.x2_grid_of_all_marked_short0812 ha hk hka hc0 hc1 hc2 G hG y δ σ
    hD hK hOut hBasic hMass hC hi hj hShort h78 hX1a hX1b h75

#print axioms grid_of_all_marked_short_hit0812
end RectangularH3.Backwards107
