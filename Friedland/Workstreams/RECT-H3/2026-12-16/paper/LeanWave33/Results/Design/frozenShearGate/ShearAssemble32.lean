import ShearCross32
import ShearHead32
import ShearExterior32
import HeteroReindex26

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
open MvPolynomial
noncomputable section
variable {s d f : ℕ}

def FullHead (a : Fin s) (S : Lab s d f) :=
  Owned a S → ∀ i j w, cell i (y j) w ∈ S

theorem extend_head {a : Fin s} {S : Lab s d f} (H : Owned a S)
    (R : ∀ i j w, cell (.inl i) (y j) w ∈ S) :
    ∀ i j w, cell i (y j) w ∈ S := by
  rintro (i|p) j
  · exact R i j
  · exact H.head p j (R a j)

theorem combined (hs : 3≤s) (h : s%3≠2) (hmod : s%3=0 → d%3=0) :
    ∃ (a : Fin s) (k : ℕ), 3*k=(s-1)*(s+2*d) ∧ Pack k (FullHead (d:=d) (f:=f) a) := by
  obtain ⟨a,l,hl,hh⟩ := full_cross (f:=f) hs h hmod
  obtain ⟨k,hk,hH⟩ := ordinary (d:=d) (f:=f) a hs h
  refine ⟨a,k+l,?_,(hH.zip hh).map ?_⟩
  · rw [Nat.mul_add,hk,hl];ring
  · rintro S ⟨H,R⟩ own
    apply extend_head own
    rintro i (j|⟨p,b⟩)
    · exact H own i j
    · exact R own i p b

theorem accounting {a b s d f u k : ℕ} (hs : 1≤s)
    (ha : a=s+d) (hb : b=s+2*d+f) (he : s=d+3*u) (hk : 3*k=(s-1)*(s+2*d)) :
    3*(k+f*(d+u*2)+(s+2*d))+(s+2*d)*L a b=3*(a*b) := by
  have hl : L a b+2=a+b := by unfold L;omega
  have ho : s-1+1=s := by omega
  have hx : 3*k+(s+2*d)=s*(s+2*d) := by
    rw [hk]
    calc
      _ = (s-1+1)*(s+2*d) := by ring
      _ = _ := by rw [ho]
  calc
    _ = (3*k+(s+2*d))+(s+2*d)*(L a b+2)+3*f*(d+u*2) := by ring
    _ = _ := by rw [hx,hl,ha,hb,he];ring

theorem local_of_head {a b r u k : ℕ} (z : Fin s)
    (ha : a=s+d) (hb : b=s+2*d+f) (he : s=d+3*u)
    (hk : 3*k=(s-1)*(s+2*d)) (head : Pack k (FullHead (d:=d) (f:=f) z))
    (hcost : 3*(a*b)≤3*r+(s+2*d)*L a b)
    (q : Owner s d ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q dir).map (eval p)).mulVec := by
  classical
  let A : Row s d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simp only [Row,Fintype.card_sum,Fintype.card_fin,ha])
  let B : Col s d f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by unfold Col;rw [Fintype.card_sum,card_owner,Fintype.card_fin,hb])
  have H := accounting (by have := z.isLt;omega : 1≤s) ha hb he hk
  have hN : Fintype.card (Fin (k+f*(d+u*2)))≤r-Fintype.card (Owner s d) := by
    rw [Fintype.card_fin,card_owner]
    omega
  obtain ⟨X,Y,h⟩ := head.zip (exterior (f:=f) z he)
  refine Hetero.reindex_local A B q dir <| Hetero.shear_slice q dir (x z) y X Y hN ?_
  intro S left right diag prod i j
  have own : Owned z S := ⟨left,right,diag⟩
  obtain ⟨P,Q⟩ := h S prod
  cases j with
  | inl j => exact P own i j
  | inr j => exact Q own j i

theorem actual_local {a b r : ℕ} (hs : 3≤s) (hmod : s%3≠2) (hd : d≤s)
    (ht : (s+2*d)%3=0) (ha : a=s+d) (hb : s+2*d≤b)
    (hcost : 3*(a*b)≤3*r+(s+2*d)*L a b)
    (q : Owner s d ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q dir).map (eval p)).mulVec := by
  let u := (s-d)/3
  let f := b-(s+2*d)
  obtain ⟨z,k,hk,head⟩ := combined (d:=d) (f:=f) hs hmod (by omega)
  exact local_of_head z ha (by unfold f;omega : b=s+2*d+f)
    (by unfold u;omega : s=d+3*u) hk head hcost q

#print axioms combined
#print axioms accounting
#print axioms local_of_head
#print axioms actual_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
