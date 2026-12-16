import ShearPool34
import ShearRowHead34
import ShearColHead34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
open MvPolynomial
variable {s d f r h : ℕ}

def Covered (s d f r : ℕ) := ∃ (a : Fin s) (k : ℕ), s+2*d+k≤r ∧
    Pack k (fun S : Lab s d f => FullHead a S ∧ Strip a S)

theorem use_prepared {a : Fin s} {k : ℕ} (P : Profile s d f h)
    (H : Pack k (P.Prepared a)) (hk : 3*k+2*h=(s-1)*(s+2*d)) (hh : h≤2)
    (hs : 5≤s) (hd : d≤s)
    (cost : 3*(s+2*d)+(s-1)*(s+2*d)+f*(2*s+d)≤3*r)
    (bad : ¬expense s d f≤r) : Covered s d f r := by
  have e := strip_pad (f:=f) hd
  unfold expense at bad
  have gap : 3≤h+(f%3*((s-d)%3))%3 := by omega
  obtain ⟨l,hl,G⟩ := P.pool a hs hd hh gap
  exact ⟨a,k+l,by omega,(H.zip G).map (fun _ p => p.2 p.1)⟩

theorem exact_fill (hs : 4≤s) (hd : d≤s)
    (cost : 3*(s+2*d)+(s-1)*(s+2*d)+f*(2*s+d)≤3*r) :
    Covered s d f r := by
  by_cases e : expense s d f≤r
  · obtain ⟨z,k,hk,K⟩ := rounded_head (d:=d) (f:=f) (by omega : 3≤s)
    obtain ⟨l,hl,G⟩ := rounded_strip (f:=f) z hs hd
    unfold expense at e
    exact ⟨z,k+l,by omega,K.zip G⟩
  have nz : ((s-1)*(s+2*d))%3≠0 := by
    unfold expense at e
    omega
  have ne : s%3≠1 := by
    intro ht
    apply nz
    rw [Nat.mul_mod,show (s-1)%3=0 by omega,Nat.zero_mul]
  have hs' : 5≤s := by omega
  by_cases ht : s%3=0
  · obtain ⟨a,P,k,hk,K⟩ := col_head (f:=f) (d:=d) (by omega : 3≤s) ht
    exact use_prepared P K hk (by omega) hs' hd cost e
  have ho : 1≤(d+1)%3 := by
    by_contra h
    apply nz
    rw [Nat.mul_mod,show (s+2*d)%3=0 by omega,Nat.mul_zero]
  obtain ⟨u,rfl⟩ : ∃ u,s=ModTwo.t u := ⟨(s-5)/3,by unfold ModTwo.t;omega⟩
  obtain ⟨P,k,hk,K⟩ := row_head (f:=f) (n:=u) ho
  exact use_prepared P K hk (by omega) hs' hd cost e

theorem pooled_local {a b : ℕ} (hs : 4≤s) (hd : d≤s)
    (ha : a=s+d) (hb : b=s+2*d+f) (cost : 3*(a*b)≤3*r+(s+2*d)*L a b)
    (q : Owner s d ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q dir).map (eval p)).mulVec := by
  classical
  let A : Row s d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simp only [Row,Fintype.card_sum,Fintype.card_fin,ha])
  let B : Col s d f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by unfold Col;rw [Fintype.card_sum,card_owner,Fintype.card_fin,hb])
  have hx := price_identity (by omega : 1≤s) ha hb
  obtain ⟨z,k,hk,X,Y,h⟩ := exact_fill (r:=r) (f:=f) hs hd (by omega)
  have hN : Fintype.card (Fin k)≤r-Fintype.card (Owner s d) := by
    rw [Fintype.card_fin,card_owner]
    omega
  refine Hetero.reindex_local A B q dir <| Hetero.shear_slice q dir (x z) y X Y hN ?_
  intro S left right diag prod i j
  have own : Owned z S := ⟨left,right,diag⟩
  obtain ⟨P,Q⟩ := h S prod
  cases j with
  | inl j => exact P own i j
  | inr j => exact Q own j i

#print axioms exact_fill
#print axioms pooled_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
