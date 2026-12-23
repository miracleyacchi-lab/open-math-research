import X2PaperOriginalLabels2159
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

/-- In the true balanced ledger of (74),(75), the complete j basic
roster fits the residual rank budget when j is starless. Here
delta≥(a−3)K is precisely the second inequality of the original
(75), not the extra marked-j condition X1. This supplies the
ordinary j-profile rank input after its selected projection spans K. -/
theorem x2_starless_j_ordinary_budget0853 {a b R : ℕ}
    (ha : 7≤a) (G : Equiv.Perm (Fin a)) (y : Fin a→ℕ)
    (j g : Fin a) (δ h₀ ell : ℕ) :
    let M := balancedOwner100 a R
    let out := G.trans (finRotate a)
    let d := fun u=>M u+M (finRotate a u)-b
    let rem := fun u=>y u%d u
    let q := fun u=>y u/d u
    let eps := fun u=>if rem u=0 then 0 else 1
    let pc := fun u=>M u-q u-eps u
    let K := b-M g
    (∀u,2≤d u) → (∀u,d u<b-M (out u)) →
    (a-3)*K≤δ → h₀+δ=K*ell →
    pc j≤(a-3)*K ∧ pc j≤δ ∧ h₀+pc j≤K*ell := by
  intro M out d rem q eps pc K hD hOut h75 hcore
  have ha₀ : 0<a := by omega
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha₀ G hD hOut
  have hNear := balanced_owner_bounds100 ha₀ (R:=R) (finRotate a g)
  have hFar := balanced_owner_bounds100 ha₀ (R:=R) (out g)
  have hG := balanced_owner_bounds100 ha₀ (R:=R) g
  have hJ := balanced_owner_bounds100 ha₀ (R:=R) j
  change R/a≤M (finRotate a g) ∧ M (finRotate a g)≤R/a+1 at hNear
  change R/a≤M (out g) ∧ M (out g)≤R/a+1 at hFar
  change R/a≤M g ∧ M g≤R/a+1 at hG
  change R/a≤M j ∧ M j≤R/a+1 at hJ
  have hd : 2≤M g+M (finRotate a g)-b := hD g
  have ho : M g+M (finRotate a g)-b<b-M (out g) := hOut g
  have hmg:=hM g
  have hmo:=hM (out g)
  have hK : b=M g+K := by
    change b=M g+(b-M g)
    omega
  have hK2 : 2≤K := by omega
  have hMJ : M j≤2*K+2 := by omega
  have hmul : 3*K≤(a-3)*K := Nat.mul_le_mul_right K (by omega)
  have hPc : pc j≤M j := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  omega

#print axioms x2_starless_j_ordinary_budget0853
end RectangularH3.X2
