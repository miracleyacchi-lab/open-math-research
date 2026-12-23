import AllMarkedShortArithmeticGrid0812
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

/-- Eliminate both slack allocations δ,σ from the exact arithmetic gate,
without changing the mark amounts or owner shift. The two lower bounds and
upper bound are the original local budget interval. -/
def markedShortWindowHit0853 (a b c : ℕ) : Prop :=
  ∃ ha : 7≤a,
    letI : NeZero a := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<7) ha)⟩
    ∃ (k : ℕ) (G : Equiv.Perm (Fin a)) (y : Fin a→ℕ),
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
    let core:=fun g=>((pc (i g)+eps (i g))*(d (i g)+1)-r (i g))+
      (q (j g)*(d (j g)+1)+eps (j g)*(r (j g)+1))
    let lowA:=fun g=>(a-4)*K g+pc (j g)
    let lowB:=fun g=>pc (j g)+(K g-min (K g) (pc (j g)-(d (j g)-r (j g))))*ell g
    let high:=fun g=>R-M g-M (p g)-pc (i g)-eps (i g)-q (j g)-eps (j g)
    (∀u,2≤d u) ∧ (∀u,d u<b-M (G u)) ∧ (∀u,d u<b-M (out u)) ∧
    (∀u,b-M (G u)+3≤pc u) ∧ (∀u,0<rem u→2*d u-rem u≤pc u) ∧
    (∀g,M (prev g)+M g≤c) ∧
    (∀g,0<rem (i g)) ∧ (∀g,0<rem (j g)) ∧
    (∀g,pc (i g)+eps (i g)+q (j g)+eps (j g)≤ell g) ∧
    (∀g,lowA g+core g≤K g*ell g) ∧
    (∀g,lowB g+core g≤K g*ell g) ∧
    (∀g,K g*ell g≤core g+high g)

private theorem low_of_budget0853 {C T L D : ℕ} (h : C+D=T) (hL : L≤D) : L+C≤T := by omega
private theorem upper_of_budget0853 {C T H D S : ℕ} (h : C+D=T) (hH : D=H-S) : T≤C+H := by omega

theorem all_marked_short_window_iff0853 {a b c : ℕ} :
    allMarkedShortHit0812 a b c ↔ markedShortWindowHit0853 a b c := by
  constructor
  · intro h
    unfold allMarkedShortHit0812 at h
    obtain ⟨ha,h⟩ := h
    let _ : NeZero a := ⟨by omega⟩
    obtain ⟨k,G,y,δ,σ,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
      hi,hj,hShort,h78,hX1a,hX1b,h75⟩ := h
    exact ⟨ha,k,G,y,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
      hi,hj,hShort,fun g=>low_of_budget0853 (h78 g) (hX1a g),
      fun g=>low_of_budget0853 (h78 g) (hX1b g),
      fun g=>upper_of_budget0853 (h78 g) (h75 g)⟩
  · intro h
    unfold markedShortWindowHit0853 at h
    obtain ⟨ha,h⟩ := h
    let _ : NeZero a := ⟨by omega⟩
    obtain ⟨k,G,y,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
      hi,hj,hShort,hA,hB,hHigh⟩ := h
    let R:=expected a b c
    let M:=balancedOwner100 a R
    let next:=finRotate a
    let prev:=next.symm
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
    let core:=fun g=>((pc (i g)+eps (i g))*(d (i g)+1)-r (i g))+
      (q (j g)*(d (j g)+1)+eps (j g)*(r (j g)+1))
    let high:=fun g=>R-M g-M (p g)-pc (i g)-eps (i g)-q (j g)-eps (j g)
    let δ:=fun g=>K g*ell g-core g
    let σ:=fun g=>high g-δ g
    refine ⟨ha,k,G,y,δ,σ,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
      hi,hj,hShort,?_,?_,?_,?_⟩
    · intro g
      have h₁ := hA g
      change core g+δ g=K g*ell g
      change (a-4)*K g+pc (j g)+core g≤K g*ell g at h₁
      dsimp only [δ]
      omega
    · intro g
      have h₁:=hA g
      change (a-4)*K g+pc (j g)+core g≤K g*ell g at h₁
      change (a-4)*K g+pc (j g)≤δ g
      dsimp only [δ]
      omega
    · intro g
      have h₁:=hB g
      change pc (j g)+(K g-min (K g) (pc (j g)-(d (j g)-r (j g))))*ell g+core g≤K g*ell g at h₁
      change pc (j g)+(K g-min (K g) (pc (j g)-(d (j g)-r (j g))))*ell g≤δ g
      dsimp only [δ]
      omega
    · intro g
      have h₁:=hHigh g
      change K g*ell g≤core g+high g at h₁
      change δ g=high g-σ g
      dsimp only [σ,δ]
      omega

theorem grid_of_marked_short_window0853 {a b c : ℕ} (h : markedShortWindowHit0853 a b c) :
    GridSpan a b c (expected a b c) :=
  grid_of_all_marked_short_hit0812 (all_marked_short_window_iff0853.mpr h)

#print axioms all_marked_short_window_iff0853
#print axioms grid_of_marked_short_window0853
end RectangularH3.Backwards107
