import ShearRoundedHead33
import ShearStrip33

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
open MvPolynomial
noncomputable section
variable {s d f : ℕ}

def expense (s d f : ℕ) :=
  (s+2*d) + ((s-1)*(s+2*d)+2)/3 + (f*(2*s+d)+2)/3

theorem rounded_strip (a : Fin s) (hs : 4≤s) (hd : d≤s) :
    ∃ k, 3*k≤f*(2*s+d)+2 ∧ Pack k (Strip (d:=d) (f:=f) a) := by
  let u := (s-d)/3
  rcases (show s=d+3*u ∨ s=d+3*u+1 ∨ s=d+3*u+2 by unfold u;omega) with he|he|he
  · refine ⟨f*(d+u*2),?_,exterior a he⟩
    rw [he]
    have eq : 3*(f*(d+u*2))=f*(2*(d+3*u)+d) := by ring
    omega
  · obtain ⟨k,hk,K⟩ := strip_one (f:=f) a hs he
    exact ⟨k,by omega,K⟩
  exact strip_two a hs he

theorem rounded_local {a b r : ℕ} (hs : 4≤s) (hd : d≤s)
    (ha : a=s+d) (hb : b=s+2*d+f) (cost : expense s d f≤r)
    (q : Owner s d ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q dir).map (eval p)).mulVec := by
  classical
  let A : Row s d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simp only [Row,Fintype.card_sum,Fintype.card_fin,ha])
  let B : Col s d f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by unfold Col;rw [Fintype.card_sum,card_owner,Fintype.card_fin,hb])
  obtain ⟨z,k,hk,H⟩ := rounded_head (d:=d) (f:=f) (by omega : 3≤s)
  obtain ⟨l,hl,G⟩ := rounded_strip (f:=f) z hs hd
  have hN : Fintype.card (Fin (k+l))≤r-Fintype.card (Owner s d) := by
    rw [Fintype.card_fin,card_owner]
    unfold expense at cost
    omega
  obtain ⟨X,Y,h⟩ := H.zip G
  refine Hetero.reindex_local A B q dir <| Hetero.shear_slice q dir (x z) y X Y hN ?_
  intro S left right diag prod i j
  have own : Owned z S := ⟨left,right,diag⟩
  obtain ⟨P,Q⟩ := h S prod
  cases j with
  | inl j => exact P own i j
  | inr j => exact Q own j i

theorem price_identity {a b : ℕ} (hs : 1≤s) (ha : a=s+d) (hb : b=s+2*d+f) :
    3*(s+2*d)+(s-1)*(s+2*d)+f*(2*s+d)+(s+2*d)*L a b=3*(a*b) := by
  have hL : L a b+2=a+b := by unfold L;omega
  calc
    _ = (s-1+1)*(s+2*d)+f*(2*s+d)+(s+2*d)*(L a b+2) := by ring
    _ = _ := by rw [show s-1+1=s by omega,hL,ha,hb];ring

theorem price_enough {a b r : ℕ} (hs : 1≤s) (ha : a=s+d) (hb : b=s+2*d+f)
    (hcost : 3*(a*b)≤3*r+(s+2*d)*L a b)
    (h : s%3=1 ∨ f%3=0 ∨ 3*(a*b)+2≤3*r+(s+2*d)*L a b) : expense s d f≤r := by
  have he := price_identity hs ha hb
  unfold expense
  rcases h with h|h|h
  · have hm : ((s-1)*(s+2*d))%3=0 := by
      rw [Nat.mul_mod,show (s-1)%3=0 by omega,Nat.zero_mul]
    omega
  · have hm : (f*(2*s+d))%3=0 := by rw [Nat.mul_mod,h,Nat.zero_mul]
    omega
  omega

#print axioms rounded_local
#print axioms price_identity
#print axioms price_enough
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
